#!/usr/bin/env python3
"""FPC parity: run procedural Free Pascal programs under fpc and PSCAL Pascal
and record where PSCAL differs.

    fpc_parity.py run    --out results.jsonl [--pascal PATH] [--fpc PATH]
                         [--jobs N] [--limit N] [--match REGEX] [--rerun STATUS,...]
                         CORPUS_DIR_OR_FILE...
    fpc_parity.py report results.jsonl [--examples N]

A corpus is any tree of .pp/.pas/.lpr files: Free Pascal's own tests/ tree
(its `{ %FAIL }`, `{ %RESULT=n }`, `{ %NORUN }` ... directives are honoured),
Rosetta Code solutions, generated programs. Corpora that are not ours
(GPL, GFDL) stay outside the repository; only fresh minimal reproductions
of a gap become fixtures.

Per program:
  1. screen: skip units, OOP (class, object, interface, generics, operator
     overloading, properties), inline assembler, and units PSCAL lacks;
     the reason is recorded.
  2. fpc: compile, then run (stdin empty). A program fpc rejects, or one
     whose exit status is not what its test expects, is not a candidate.
  3. pascal --no-cache: same stdin, same working-directory layout.
  4. compare stdout and exit status.

Statuses: match, pscal_compile, pscal_runtime, output_diff, exit_diff,
pscal_timeout, and skip_* / fpc_* for programs that were not compared.
Results are one JSON object per line; a rerun skips programs already
recorded unless their status is named in --rerun. Compared programs also
carry wall times (fpc_run_s: the native run; pscal_s: compile plus run),
rough figures from small test programs, not benchmarks.
"""

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from collections import Counter, defaultdict

SUFFIXES = (".pp", ".pas", ".lpr")

# Units a non-OOP program may use and PSCAL provides (or treats as built in).
ALLOWED_UNITS = {
    "system", "sysutils", "math", "strutils", "crt", "dos", "types", "objpas",
    "ctypes", "unix", "baseunix", "strings", "md5", "typinfo", "classes",
    "dateutils",
}
# baseunix/unix/ctypes are allowed only so the screen does not hide what a
# program does with them; PSCAL lacks most of them and the run says so.
ALLOWED_UNITS -= {"unix", "baseunix", "ctypes"}

SKIP_DIRECTIVES = {
    "FAIL": "skip_expected_compile_failure",
    "NORUN": "skip_norun",
    "INTERACTIVE": "skip_interactive",
    "NEEDLIBRARY": "skip_needs_library",
    "GRAPH": "skip_graph",
    "RECOMPILE": "skip_recompile",
    "FILES": "skip_needs_files",
    "EXPECTMSGS": "skip_compiler_messages",
    "NEEDEDAFTER": "skip_needed_after",
    "DELFILES": "skip_needs_files",
}

OOP_PATTERNS = [
    (re.compile(r"\bclass\b", re.I), "class"),
    (re.compile(r"=\s*(packed\s+)?object\b", re.I), "object type"),
    (re.compile(r"=\s*interface\b", re.I), "interface type"),
    (re.compile(r"\b(generic|specialize)\b", re.I), "generics"),
    (re.compile(r"^\s*operator\b", re.I | re.M), "operator overloading"),
    (re.compile(r"\bproperty\b", re.I), "property"),
    (re.compile(r"\b(constructor|destructor|inherited)\b", re.I), "constructor/destructor"),
    (re.compile(r"\boverload\s*;", re.I), "routine overloading"),
    (re.compile(r"\basm\b", re.I), "inline assembler"),
    (re.compile(r"\{\$mode\s+(delphi|macpas|iso|extendedpascal)\b", re.I), "other dialect mode"),
]

_print_lock = threading.Lock()


def log(msg):
    with _print_lock:
        print(msg, flush=True)


def read_text(path):
    with open(path, "rb") as f:
        return f.read().decode("latin-1")


def strip_comments_and_strings(src):
    """Code with comments and string literals blanked, for screening."""
    out = []
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        if c == "{" and not src.startswith("{$", i):
            j = src.find("}", i + 1)
            i = n if j < 0 else j + 1
            out.append(" ")
        elif src.startswith("(*", i):
            j = src.find("*)", i + 2)
            i = n if j < 0 else j + 2
            out.append(" ")
        elif src.startswith("//", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif c == "'":
            j = i + 1
            while j < n:
                if src[j] == "'":
                    if j + 1 < n and src[j + 1] == "'":
                        j += 2
                        continue
                    break
                j += 1
            out.append("''")
            i = j + 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


DIRECTIVE_RE = re.compile(r"\{\s*%([A-Z_]+)\s*(?:=\s*([^}]*))?\}")


def parse_directives(src):
    head = src[:4000]
    return {m.group(1).upper(): (m.group(2) or "").strip() for m in DIRECTIVE_RE.finditer(head)}


def target_matches(value, names):
    items = [v.strip().lower() for v in value.split(",") if v.strip()]
    return any(v in names for v in items)


USES_RE = re.compile(r"\buses\b(.*?);", re.I | re.S)


def screen(path, src):
    """None when the program is a candidate, else a skip status and detail."""
    d = parse_directives(src)
    for name, status in SKIP_DIRECTIVES.items():
        if name in d:
            return status, name
    if "TARGET" in d and not target_matches(d["TARGET"], {"darwin", "unix", "macos", "macosx"}):
        return "skip_target", d["TARGET"]
    if "SKIPTARGET" in d and target_matches(d["SKIPTARGET"], {"darwin", "unix", "macos", "macosx"}):
        return "skip_target", "SKIPTARGET " + d["SKIPTARGET"]
    if "CPU" in d and not target_matches(d["CPU"], {"aarch64", "arm64", "all"}):
        return "skip_cpu", d["CPU"]
    code = strip_comments_and_strings(src)
    first = re.search(r"\b(program|unit|library)\b", code, re.I)
    if first and first.group(1).lower() != "program":
        return "skip_not_program", first.group(1).lower()
    for pat, why in OOP_PATTERNS:
        if pat.search(code):
            return "skip_oop", why
    for m in USES_RE.finditer(code):
        for unit in re.split(r"\s*,\s*", m.group(1).strip()):
            unit = re.split(r"\s+in\s+", unit, flags=re.I)[0].strip().lower()
            if unit and unit not in ALLOWED_UNITS:
                return "skip_unit", unit
    return None


_last_elapsed = threading.local()


def run(cmd, cwd, timeout, stdin_bytes=b""):
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, cwd=cwd, input=stdin_bytes, capture_output=True, timeout=timeout)
        return p.returncode, p.stdout, p.stderr, False
    except subprocess.TimeoutExpired as e:
        return None, e.stdout or b"", e.stderr or b"", True
    finally:
        _last_elapsed.value = time.monotonic() - t0


def elapsed():
    """Wall seconds of this thread's last run(), for the timing fields."""
    return round(getattr(_last_elapsed, "value", 0.0), 4)


NORMALISE = [
    (re.compile(r"^L\d+:\s*"), ""),
    (re.compile(r"line \d+(, column \d+)?", re.I), "line N"),
    (re.compile(r"Offset: \d+"), "Offset: N"),
    (re.compile(r"'[^']*'"), "'X'"),
    (re.compile(r'"[^"]*"'), '"X"'),
    (re.compile(r"\b\d+\b"), "N"),
    (re.compile(r"0x[0-9a-fA-F]+"), "ADDR"),
]


def signature(stderr_text):
    for line in stderr_text.splitlines():
        s = line.strip()
        if not s or s.startswith("[VM") or s.startswith("---") or s.startswith("Warning:"):
            continue
        for pat, rep in NORMALISE:
            s = pat.sub(rep, s)
        return s[:200]
    return "(no message)"


def first_diff(a, b):
    al, bl = a.splitlines(), b.splitlines()
    for i in range(max(len(al), len(bl))):
        x = al[i] if i < len(al) else "<missing>"
        y = bl[i] if i < len(bl) else "<missing>"
        if x != y:
            return {"line": i + 1, "fpc": x[:200], "pscal": y[:200]}
    return None


def check(path, args):
    rec = {"file": path}
    try:
        src = read_text(path)
    except OSError as e:
        rec.update(status="skip_unreadable", detail=str(e))
        return rec
    sk = screen(path, src)
    if sk:
        rec.update(status=sk[0], detail=sk[1])
        return rec
    d = parse_directives(src)
    expected_rc = 0
    if "RESULT" in d:
        try:
            expected_rc = int(d["RESULT"].split()[0])
        except ValueError:
            pass
    opts = d.get("OPT", "").split()
    tmp = tempfile.mkdtemp(prefix="fpcpar-", dir=args.work)
    try:
        base = os.path.basename(path)
        local = os.path.join(tmp, base)
        shutil.copyfile(path, local)
        fpc_dir = os.path.join(tmp, "fpc")
        ps_dir = os.path.join(tmp, "pscal")
        os.makedirs(fpc_dir)
        os.makedirs(ps_dir)
        exe = os.path.join(fpc_dir, "prog")
        rc, out, err, to = run([args.fpc, "-v0", "-o" + exe, "-FE" + fpc_dir] + opts + [local],
                               tmp, args.fpc_timeout)
        if (to or rc != 0 or not os.path.exists(exe)) and "-M" not in " ".join(opts):
            # Much code in the wild (Rosetta's Delphi-flavoured entries) needs
            # objfpc mode: Result, long strings. Retry there and give PSCAL the
            # same mode through directives at the top of its copy.
            rc, out2, err2, to = run([args.fpc, "-v0", "-Mobjfpc", "-Sh", "-o" + exe, "-FE" + fpc_dir]
                                     + opts + [local], tmp, args.fpc_timeout)
            if not to and rc == 0 and os.path.exists(exe):
                rec["mode"] = "objfpc"
                with open(local, "w", encoding="latin-1") as f:
                    f.write("{$mode objfpc}{$H+}" + src)
        if to or rc != 0 or not os.path.exists(exe):
            rec.update(status="fpc_compile_fail", detail=signature((out + err).decode("latin-1")))
            return rec
        frc, fout, ferr, fto = run([exe], fpc_dir, args.run_timeout)
        rec["fpc_run_s"] = elapsed()
        if fto:
            rec.update(status="fpc_timeout")
            return rec
        if frc != expected_rc:
            rec.update(status="fpc_unexpected_exit", detail=f"rc {frc}, test expects {expected_rc}")
            return rec
        prc, pout, perr, pto = run([args.pascal, "--no-cache", local], ps_dir, args.pscal_timeout)
        # Compile plus run: PSCAL compiles on every --no-cache start.
        rec["pscal_s"] = elapsed()
        ptext = perr.decode("latin-1", "replace")
        rec.update(fpc_rc=frc, pscal_rc=prc)
        if pto:
            rec.update(status="pscal_timeout")
        elif prc == frc and pout == fout:
            rec.update(status="match")
        elif prc != 0 and frc == 0 and not pout and re.search(
                r"(Compiler error|Parser error|Compilation failed|Semantic error|"
                r"[Uu]ndefined|[Uu]nexpected token|not supported)", ptext):
            rec.update(status="pscal_compile", signature=signature(ptext))
        elif prc != 0 and frc == 0:
            rec.update(status="pscal_runtime", signature=signature(ptext))
        elif pout != fout:
            rec.update(status="output_diff",
                       diff=first_diff(fout.decode("latin-1"), pout.decode("latin-1")),
                       signature=signature(ptext) if ptext.strip() else "(stdout differs)")
        else:
            rec.update(status="exit_diff", signature=signature(ptext) or f"rc {prc} vs {frc}")
        if rec["status"] != "match":
            rec["stderr_head"] = "\n".join(ptext.splitlines()[:6])[:600]
        return rec
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def collect(paths, match):
    rx = re.compile(match) if match else None
    files = []
    for p in paths:
        if os.path.isfile(p):
            files.append(os.path.abspath(p))
            continue
        for root, _, names in os.walk(p):
            for name in sorted(names):
                if name.lower().endswith(SUFFIXES):
                    full = os.path.abspath(os.path.join(root, name))
                    if not rx or rx.search(full):
                        files.append(full)
    return sorted(set(files))


def cmd_run(args):
    done = {}
    if os.path.exists(args.out):
        with open(args.out) as f:
            for line in f:
                try:
                    r = json.loads(line)
                    done[r["file"]] = r["status"]
                except (ValueError, KeyError):
                    pass
    rerun = set(s for s in (args.rerun or "").split(",") if s)
    files = [p for p in collect(args.paths, args.match)
             if p not in done or done[p] in rerun]
    if args.limit:
        files = files[: args.limit]
    os.makedirs(args.work, exist_ok=True)
    log(f"{len(files)} program(s) to check, {len(done)} already recorded")
    counts = Counter()
    lock = threading.Lock()
    with open(args.out, "a") as out, \
            concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futs = {pool.submit(check, p, args): p for p in files}
        for i, fut in enumerate(concurrent.futures.as_completed(futs), 1):
            try:
                rec = fut.result()
            except Exception as e:  # a harness bug must not lose the batch
                rec = {"file": futs[fut], "status": "harness_error", "detail": repr(e)}
            with lock:
                out.write(json.dumps(rec) + "\n")
                out.flush()
                counts[rec["status"]] += 1
            if i % 100 == 0 or i == len(files):
                log(f"[{i}/{len(files)}] " + ", ".join(f"{k} {v}" for k, v in counts.most_common()))
    return 0


def cmd_report(args):
    latest = {}
    with open(args.results) as f:
        for line in f:
            try:
                r = json.loads(line)
                latest[r["file"]] = r
            except (ValueError, KeyError):
                pass
    recs = list(latest.values())
    by_status = Counter(r["status"] for r in recs)
    compared = sum(v for k, v in by_status.items()
                   if not k.startswith("skip_") and not k.startswith("fpc_"))
    print(f"# FPC parity report\n\n{len(recs)} programs; {compared} compared, "
          f"{by_status.get('match', 0)} match.\n")
    print("## Statuses\n")
    for k, v in by_status.most_common():
        print(f"- {k}: {v}")
    groups = defaultdict(list)
    for r in recs:
        if r["status"] in ("pscal_compile", "pscal_runtime", "output_diff", "exit_diff", "pscal_timeout"):
            groups[(r["status"], r.get("signature", ""))].append(r)
    print("\n## Gaps, most programs first\n")
    for (status, sig), rs in sorted(groups.items(), key=lambda kv: -len(kv[1])):
        print(f"### {len(rs)} x {status}: {sig}\n")
        for r in rs[: args.examples]:
            line = f"- {r['file']}"
            if r.get("diff"):
                line += f" (line {r['diff']['line']}: fpc {r['diff']['fpc']!r} / pscal {r['diff']['pscal']!r})"
            print(line)
        print()
    skips = Counter((r["status"], r.get("detail", "")) for r in recs if r["status"].startswith("skip_"))
    print("## Most common skip reasons\n")
    for (k, d), v in skips.most_common(25):
        print(f"- {v} x {k}: {d}")
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("paths", nargs="+")
    r.add_argument("--out", required=True)
    r.add_argument("--pascal", default=shutil.which("pascal") or "pascal")
    r.add_argument("--fpc", default=shutil.which("fpc") or "fpc")
    r.add_argument("--jobs", type=int, default=8)
    r.add_argument("--limit", type=int, default=0)
    r.add_argument("--match", default="")
    r.add_argument("--rerun", default="", help="comma-separated statuses to check again")
    r.add_argument("--work", default=os.path.join(tempfile.gettempdir(), "fpc-parity-work"))
    r.add_argument("--fpc-timeout", type=float, default=120)
    r.add_argument("--run-timeout", type=float, default=10)
    r.add_argument("--pscal-timeout", type=float, default=30)
    rp = sub.add_parser("report")
    rp.add_argument("results")
    rp.add_argument("--examples", type=int, default=3)
    args = ap.parse_args()
    return cmd_run(args) if args.cmd == "run" else cmd_report(args)


if __name__ == "__main__":
    sys.exit(main())
