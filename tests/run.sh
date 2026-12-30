#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# This runner ships inside the pascal repo at tests/. The .pas corpus
# (tests/Pascal), the compiler regression suite (tests/compiler/pascal), the
# shared harness + CLI fixtures (tests/tools) and the runtime units (../lib)
# are all vendored beside it, so the repo runs self-contained with no umbrella
# tree. PASCAL_BIN defaults to the standalone build (../build/pascal); callers
# can override it, e.g. the umbrella points it at build/bin/pascal over this same
# corpus.
TESTS_DIR="$SCRIPT_DIR"
EX_DIR="$(cd "$SCRIPT_DIR/../examples" && pwd)"
PASCAL_BIN="${PASCAL_BIN:-$SCRIPT_DIR/../build/pascal}"
export PASCAL_BIN
PASCAL_ARGS=(--no-cache)
export TEST_TIMEOUT="${TEST_TIMEOUT:-25}"

# Runs the command, and ends it when it takes longer than $TEST_TIMEOUT seconds.
in_time() {
    perl "$TESTS_DIR/tools/run_with_timeout.pl" "$TEST_TIMEOUT" "$@"
}

# Shared result formatting helpers
. "$TESTS_DIR/tools/harness_utils.sh"
harness_init

shift_mtime() {
    local path="$1"
    local delta="$2"
    python3 - "$path" "$delta" <<'PY'
import os
import sys
import time

path = sys.argv[1]
delta = float(sys.argv[2])
try:
    st = os.stat(path)
except FileNotFoundError:
    sys.exit(1)
now = time.time()
if delta >= 0:
    base = max(st.st_mtime, now)
else:
    base = min(st.st_mtime, now)
target = base + delta
if target < 0:
    target = 0.0
os.utime(path, (target, target))
PY
}

has_ext_builtin_category() {
    local binary="$1"
    local category="$2"
    set +e
    "$binary" --dump-ext-builtins | grep -Ei "^category[[:space:]]+${category}$" >/dev/null
    local status=$?
    set -e
    return $status
}

strip_ansi_inplace() {
    local path="$1"
    perl -pe 's/\e\[[0-9;?]*[ -\/]*[@-~]//g; s/\e\][^\a]*(?:\a|\e\\)//g' "$path" > "$path.clean"
    mv "$path.clean" "$path"
}

normalise_pascal_stdout() {
    local path="$1"
    strip_ansi_inplace "$path"
    perl -pe 's/pid=[0-9]+/pid=<PID>/g' "$path" > "$path.clean"
    mv "$path.clean" "$path"
    perl -ne 'print unless /^[12][0-9]{3}-[01][0-9]-[0-3][0-9]/' "$path" > "$path.clean"
    mv "$path.clean" "$path"
}

normalise_pascal_stderr() {
    local path="$1"
    strip_ansi_inplace "$path"
    perl -0 -pe 's/^Compilation successful.*\n//m; s/^Loaded cached bytecode.*\n//m' "$path" > "$path.clean"
    mv "$path.clean" "$path"
    perl -ne 'print unless /Warning: user-defined .* overrides builtin/' "$path" > "$path.clean"
    mv "$path.clean" "$path"
    perl -ne 'print unless /Compiler warning: assigning .* may lose precision/' "$path" > "$path.clean"
    mv "$path.clean" "$path"
    perl -ne 'print unless /Compiler warning: range check error while evaluating constants/' "$path" > "$path.clean"
    mv "$path.clean" "$path"
}

run_pascal_ext_builtin_dump() {
    local label="$1"
    local tmp_out tmp_err
    tmp_out=$(mktemp)
    tmp_err=$(mktemp)

    set +e
    in_time "$PASCAL_BIN" --dump-ext-builtins >"$tmp_out" 2>"$tmp_err"
    local status=$?
    set -e

    if [ $status -ne 0 ]; then
        printf 'pascal --dump-ext-builtins exited with %d for %s\n' "$status" "$label"
        if [ -s "$tmp_err" ]; then
            printf 'stderr:\n%s\n' "$(cat "$tmp_err")"
        fi
        rm -f "$tmp_out" "$tmp_err"
        return 1
    fi

    if [ -s "$tmp_err" ]; then
        printf 'pascal --dump-ext-builtins produced stderr for %s:\n%s\n' "$label" "$(cat "$tmp_err")"
        rm -f "$tmp_out" "$tmp_err"
        return 1
    fi

    if ! python3 - "$tmp_out" <<'PY'
import sys

path = sys.argv[1]
seen = set()
groups = {}
DEFAULT_GROUP = 'default'
with open(path, 'r', encoding='utf-8') as fh:
    for idx, raw_line in enumerate(fh, 1):
        line = raw_line.rstrip('\n')
        if not line:
            continue
        parts = line.split()
        if not parts:
            continue
        tag = parts[0]
        if tag == 'category':
            if len(parts) != 2:
                print(f"Invalid category line {idx}: {raw_line.rstrip()}", file=sys.stderr)
                sys.exit(1)
            seen.add(parts[1])
            groups.setdefault(parts[1], set())
        elif tag == 'group':
            if len(parts) != 3:
                print(f"Invalid group line {idx}: {raw_line.rstrip()}", file=sys.stderr)
                sys.exit(1)
            if parts[1] not in seen:
                print(f"Group references unknown category on line {idx}: {raw_line.rstrip()}", file=sys.stderr)
                sys.exit(1)
            groups.setdefault(parts[1], set()).add(parts[2])
        elif tag == 'function':
            if len(parts) != 4:
                print(f"Invalid function line {idx}: {raw_line.rstrip()}", file=sys.stderr)
                sys.exit(1)
            category, group = parts[1], parts[2]
            if category not in seen:
                print(f"Function references unknown category on line {idx}: {raw_line.rstrip()}", file=sys.stderr)
                sys.exit(1)
            if group != DEFAULT_GROUP and group not in groups.get(category, set()):
                print(f"Function references unknown group on line {idx}: {raw_line.rstrip()}", file=sys.stderr)
                sys.exit(1)
        else:
            print(f"Unknown directive on line {idx}: {raw_line.rstrip()}", file=sys.stderr)
            sys.exit(1)
sys.exit(0)
PY
    then
        printf 'pascal --dump-ext-builtins emitted unexpected directives for %s\n' "$label"
        printf '%s\n' "$(cat "$tmp_out")"
        rm -f "$tmp_out" "$tmp_err"
        return 1
    fi

    rm -f "$tmp_out" "$tmp_err"
    return 0
}

pascal_cli_version() {
    local tmp_out tmp_err
    tmp_out=$(mktemp)
    tmp_err=$(mktemp)

    set +e
    in_time "$PASCAL_BIN" -v >"$tmp_out" 2>"$tmp_err"
    local status=$?
    set -e

    local issues=()
    if [ $status -ne 0 ]; then
        issues+=("pascal -v exited with $status")
    fi
    if [ -s "$tmp_err" ]; then
        issues+=("pascal -v wrote to stderr:\n$(cat "$tmp_err")")
    fi
    if ! grep -q "latest tag:" "$tmp_out"; then
        issues+=("pascal -v stdout missing 'latest tag:' line:\n$(cat "$tmp_out")")
    fi

    rm -f "$tmp_out" "$tmp_err"

    if [ ${#issues[@]} -eq 0 ]; then
        return 0
    fi

    printf '%s\n' "${issues[@]}"
    return 1
}

pascal_cli_dump_ast_json() {
    local fixture="$SCRIPT_DIR/tools/fixtures/cli_pascal.pas"
    if [ ! -f "$fixture" ]; then
        printf 'Pascal CLI fixture missing at %s\n' "$fixture"
        return 1
    fi

    local tmp_out tmp_err
    tmp_out=$(mktemp)
    tmp_err=$(mktemp)

    set +e
    in_time "$PASCAL_BIN" --no-cache --dump-ast-json "$fixture" >"$tmp_out" 2>"$tmp_err"
    local status=$?
    set -e

    local issues=()
    if [ $status -ne 0 ]; then
        issues+=("pascal --dump-ast-json exited with $status")
    fi
    if ! grep -q "Dumping AST" "$tmp_err"; then
        issues+=("stderr missing 'Dumping AST' banner:\n$(cat "$tmp_err")")
    fi
    if ! grep -q '"type"' "$tmp_out"; then
        issues+=("stdout missing type entries:\n$(cat "$tmp_out")")
    fi

    rm -f "$tmp_out" "$tmp_err"

    if [ ${#issues[@]} -eq 0 ]; then
        return 0
    fi

    printf '%s\n' "${issues[@]}"
    return 1
}

pascal_cli_vm_trace() {
    local fixture="$SCRIPT_DIR/tools/fixtures/cli_pascal.pas"
    if [ ! -f "$fixture" ]; then
        printf 'Pascal CLI fixture missing at %s\n' "$fixture"
        return 1
    fi

    local tmp_out tmp_err
    tmp_out=$(mktemp)
    tmp_err=$(mktemp)

    set +e
    in_time "$PASCAL_BIN" --no-cache --vm-trace-head=3 "$fixture" >"$tmp_out" 2>"$tmp_err"
    local status=$?
    set -e

    local issues=()
    if [ $status -ne 0 ]; then
        issues+=("pascal --vm-trace-head exited with $status")
    fi
    if ! grep -q "[VM-TRACE]" "$tmp_err"; then
        issues+=("stderr missing [VM-TRACE] entries:\n$(cat "$tmp_err")")
    fi

    rm -f "$tmp_out" "$tmp_err"

    if [ ${#issues[@]} -eq 0 ]; then
        return 0
    fi

    printf '%s\n' "${issues[@]}"
    return 1
}

run_pascal_fixture() {
    local test_name="$1"
    local input_file="$SCRIPT_DIR/Pascal/$test_name.in"
    local stdout_expect="$SCRIPT_DIR/Pascal/$test_name.out"
    local stderr_expect="$SCRIPT_DIR/Pascal/$test_name.err"
    local disasm_expect="$SCRIPT_DIR/Pascal/$test_name.disasm"
    local sqlite_marker="$SCRIPT_DIR/Pascal/$test_name.sqlite"
    local net_marker="$SCRIPT_DIR/Pascal/$test_name.net"

    local details=()
    local status="PASS"

    if [ "$test_name" = "SDLFeaturesTest" ] || [ "$test_name" = "GetScreenSizeTest" ]; then
        if [ "$PASCAL_GRAPHICS_AVAILABLE" -ne 1 ]; then
            harness_report SKIP "pascal_${test_name}" "Pascal fixture $test_name" "Graphics builtins unavailable"
            return
        fi
        if [ "${RUN_SDL:-0}" != "1" ] && { [ "$SDL_ENABLED" -eq 0 ] || [ "${SDL_VIDEODRIVER:-}" = "dummy" ]; }; then
            harness_report SKIP "pascal_${test_name}" "Pascal fixture $test_name" "SDL disabled"
            return
        fi
    fi

    # The HTTP/API and socket fixtures call the libcurl-backed networking builtins
    # (HttpSession/HttpRequest, apiSend/apiReceive, socketCreate). A minimal pscal-core
    # build omits libcurl, so those builtins fail at runtime. Skip them when the
    # capability is absent, the same way the SocketSendReceiveTest .net marker is
    # gated. Forcing RUN_NET_TESTS=1 opts them back in when curl is present.
    case "$test_name" in
        ApiSendReceiveTest|HttpAsyncFileURL|HttpFetchDataURL|HttpHeadersFileURL|HttpRequestToFileFileURL|SocketDoesNotWait|SocketPollLoopback|SocketSendPeerGone)
            if [ "$PASCAL_HTTP_AVAILABLE" -ne 1 ] && [ "${RUN_NET_TESTS:-0}" != "1" ]; then
                harness_report SKIP "pascal_${test_name}" "Pascal fixture $test_name" "libcurl-based networking unavailable"
                return
            fi
            ;;
    esac

    if [ -f "$sqlite_marker" ] && [ "$PASCAL_SQLITE_AVAILABLE" -ne 1 ]; then
        harness_report SKIP "pascal_${test_name}" "Pascal fixture $test_name" "SQLite builtins disabled"
        return
    fi

    if [ -f "$net_marker" ] && [ "${RUN_NET_TESTS:-0}" != "1" ]; then
        harness_report SKIP "pascal_${test_name}" "Pascal fixture $test_name" "Network tests disabled (set RUN_NET_TESTS=1)"
        return
    fi

    local actual_out actual_err disasm_stderr
    actual_out=$(mktemp)
    actual_err=$(mktemp)

    if [ -f "$disasm_expect" ]; then
        disasm_stderr=$(mktemp)
        set +e
        (cd "$SCRIPT_DIR" && in_time "$PASCAL_BIN" "${PASCAL_ARGS[@]}" --dump-bytecode-only "Pascal/$test_name") \
            > /dev/null 2> "$disasm_stderr"
        local disasm_status=$?
        set -e
        strip_ansi_inplace "$disasm_stderr"
        perl -ne 'print unless /^Loaded cached bytecode/' "$disasm_stderr" > "$disasm_stderr.clean"
        mv "$disasm_stderr.clean" "$disasm_stderr"
        if [ $disasm_status -ne 0 ]; then
            status="FAIL"
            details+=("Disassembly exited with status $disasm_status")
            if [ -s "$disasm_stderr" ]; then
                details+=("Disassembly stderr:\n$(cat "$disasm_stderr")")
            fi
        else
            set +e
            diff_output=$(diff -u "$disasm_expect" "$disasm_stderr")
            local diff_status=$?
            set -e
            if [ $diff_status -ne 0 ]; then
                status="FAIL"
                if [ $diff_status -eq 1 ]; then
                    details+=("Disassembly mismatch:\n$diff_output")
                else
                    details+=("Disassembly diff failed with status $diff_status")
                fi
            fi
        fi
        rm -f "$disasm_stderr"
    fi

    if [ "$status" = "PASS" ]; then
        set +e
        if [ "$test_name" = "SDLFeaturesTest" ]; then
            (cd "$SCRIPT_DIR" && printf 'Q\n' | in_time "$PASCAL_BIN" "${PASCAL_ARGS[@]}" "Pascal/$test_name" > "$actual_out" 2> "$actual_err")
        elif [ -f "$input_file" ]; then
            (cd "$SCRIPT_DIR" && in_time "$PASCAL_BIN" "${PASCAL_ARGS[@]}" "Pascal/$test_name" < "$input_file" > "$actual_out" 2> "$actual_err")
        else
            (cd "$SCRIPT_DIR" && in_time "$PASCAL_BIN" "${PASCAL_ARGS[@]}" "Pascal/$test_name" > "$actual_out" 2> "$actual_err")
        fi
        local run_status=$?
        set -e

        if [ "$test_name" = "SDLFeaturesTest" ]; then
            # It says where the pointer is, which is up to the display.
            sed '/^\[Mouse\] /d' "$actual_out" > "$actual_out.kept" && mv "$actual_out.kept" "$actual_out"
        fi
        normalise_pascal_stdout "$actual_out"
        normalise_pascal_stderr "$actual_err"
        if [ ! -f "$stderr_expect" ]; then
            head -n 2 "$actual_err" > "$actual_err.trim"
            mv "$actual_err.trim" "$actual_err"
        fi

        if [ -f "$stdout_expect" ]; then
            set +e
            diff_output=$(diff -u "$stdout_expect" "$actual_out")
            local diff_status=$?
            set -e
            if [ $diff_status -ne 0 ]; then
                status="FAIL"
                if [ $diff_status -eq 1 ]; then
                    details+=("stdout mismatch:\n$diff_output")
                else
                    details+=("diff on stdout failed with status $diff_status")
                fi
            fi
        else
            if [ -s "$actual_out" ]; then
                status="FAIL"
                details+=("Unexpected stdout:\n$(cat "$actual_out")")
            fi
        fi

        if [ -f "$stderr_expect" ]; then
            set +e
            diff_output=$(diff -u "$stderr_expect" "$actual_err")
            local diff_status=$?
            set -e
            if [ $diff_status -ne 0 ]; then
                status="FAIL"
                if [ $diff_status -eq 1 ]; then
                    details+=("stderr mismatch:\n$diff_output")
                else
                    details+=("diff on stderr failed with status $diff_status")
                fi
            fi
            if [ $run_status -eq 0 ] && [ "$status" = "PASS" ]; then
                status="FAIL"
                details+=("Expected non-zero exit but got $run_status")
            fi
        else
            if [ $run_status -ne 0 ]; then
                status="FAIL"
                details+=("pscal run exited with $run_status")
                if [ -s "$actual_err" ]; then
                    details+=("stderr:\n$(cat "$actual_err")")
                fi
            elif [ -s "$actual_err" ]; then
                status="FAIL"
                details+=("Unexpected stderr:\n$(cat "$actual_err")")
            fi
        fi
    fi

    rm -f "$actual_out" "$actual_err"

    if [ "$status" = "PASS" ]; then
        harness_report PASS "pascal_${test_name}" "Pascal fixture $test_name"
    else
        harness_report FAIL "pascal_${test_name}" "Pascal fixture $test_name" "${details[@]}"
    fi
}

run_cache_staleness_test() {
    local tmp_home src_dir src_file
    tmp_home=$(mktemp -d)
    src_dir=$(mktemp -d)
    src_file="$src_dir/CacheStalenessTest"

    cat > "$src_file" <<'EOF'
program CacheStalenessTest;
begin
  writeln('first');
end.
EOF

    shift_mtime "$src_file" -5

    set +e
    (cd "$src_dir" && HOME="$tmp_home" in_time "$PASCAL_BIN" "CacheStalenessTest" > "$tmp_home/out1" 2> "$tmp_home/err1")
    local status1=$?
    set -e

    if [ $status1 -ne 0 ]; then
        printf 'Initial run exited with %d\n' "$status1"
        printf 'stderr:\n%s\n' "$(cat "$tmp_home/err1")"
        rm -rf "$tmp_home" "$src_dir"
        return 1
    fi

    if ! grep -q 'first' "$tmp_home/out1"; then
        printf 'Initial run output missing expected text\n'
        rm -rf "$tmp_home" "$src_dir"
        return 1
    fi

    cat > "$src_file" <<'EOF'
program CacheStalenessTest;
begin
  writeln('second');
end.
EOF

    shift_mtime "$src_file" 5

    set +e
    (cd "$src_dir" && HOME="$tmp_home" in_time "$PASCAL_BIN" "CacheStalenessTest" > "$tmp_home/out2" 2> "$tmp_home/err2")
    local status2=$?
    set -e

    local issues=()

    if [ $status2 -ne 0 ]; then
        issues+=("Second run exited with $status2")
    fi

    if ! grep -q 'second' "$tmp_home/out2"; then
        issues+=("Cache invalidation failed; stdout:\n$(cat "$tmp_home/out2")")
    fi

    rm -rf "$tmp_home" "$src_dir"

    if [ ${#issues[@]} -eq 0 ]; then
        return 0
    fi

    printf '%s\n' "${issues[@]}"
    return 1
}

# A program with record and interface locals loads from the bytecode cache on
# its second run. The compiler used to pool their default values as constants
# the cache's codec cannot encode, so such a program recompiled on every run.
# Covers a record local (the original report), an anonymous record, a record
# constructor, a record function result, an interface local, and new() on a
# record's pointer field, which needs the field's type rebuilt after loading.
run_cache_record_local_test() {
    local tmp_home src_dir
    tmp_home=$(mktemp -d)
    src_dir=$(mktemp -d)

    cat > "$src_dir/CacheRecordLocal.pas" <<'EOF'
program CacheRecordLocal;
type
  PNode = ^Node;
  Node = record
    val: integer;
    next: PNode;
  end;
  P = record
    x, y: integer;
    head: PNode;
  end;
  ILogger = interface
    procedure Log(const msg: string);
  end;
  TLogger = record
    Prefix: string;
    procedure Log(const msg: string);
  end;

procedure TLogger.Log(const msg: string);
begin
  writeln(Prefix, msg);
end;

function MakeP(ax, ay: integer): P;
begin
  MakeP.x := ax;
  MakeP.y := ay;
end;

procedure Show;
var
  p: P;
  anon: record k: integer; end;
  logger: TLogger;
  sink: ILogger;
begin
  p.x := 3;
  p.y := 4;
  new(p.head);
  p.head^.val := p.x + p.y;
  anon.k := p.head^.val * 2;
  writeln(p.head^.val, ' ', anon.k);
  dispose(p.head);
  p := (x: 5; y: 6; head: nil);
  writeln(p.x + p.y);
  p := MakeP(7, 8);
  writeln(p.x + p.y);
  if sink = nil then
  begin
    logger.Prefix := 'log: ';
    sink := logger;
    sink.Log('ok');
  end;
end;

begin
  Show;
end.
EOF

    local expected
    expected=$'7 14\n11\n15\nlog: ok'
    local issues=()
    local run
    for run in 1 2; do
        set +e
        (cd "$src_dir" && HOME="$tmp_home" in_time "$PASCAL_BIN" --verbose CacheRecordLocal.pas \
            > "$tmp_home/out$run" 2> "$tmp_home/err$run")
        local status=$?
        set -e
        strip_ansi_inplace "$tmp_home/out$run"
        if [ $status -ne 0 ]; then
            issues+=("Run $run exited with $status; stderr:\n$(cat "$tmp_home/err$run")")
        elif [ "$(cat "$tmp_home/out$run")" != "$expected" ]; then
            issues+=("Run $run printed:\n$(cat "$tmp_home/out$run")")
        fi
    done
    if ! grep -q 'Loaded cached bytecode' "$tmp_home/err2"; then
        issues+=("Second run recompiled instead of loading the cache; stderr:\n$(cat "$tmp_home/err2")")
    fi

    rm -rf "$tmp_home" "$src_dir"

    if [ ${#issues[@]} -eq 0 ]; then
        return 0
    fi

    printf '%b\n' "${issues[@]}"
    return 1
}

if [ ! -x "$PASCAL_BIN" ]; then
    echo "pascal binary not found at $PASCAL_BIN" >&2
    exit 1
fi

TEST_HOME=$(mktemp -d)
export HOME="$TEST_HOME"
trap 'rm -rf "$TEST_HOME"' EXIT

# Runtime units are at ../lib, a copy of the umbrella's lib/pascal. The
# harness copies them into a scratch root, because an installed lib could be
# read-only. Default the scratch root to a temp dir; honour PASCAL_LIB_DIR.
VENDOR_LIB="$TESTS_DIR/../lib"
if [ -n "${PASCAL_LIB_DIR:-}" ]; then
    PASCAL_LIB_ROOT="$PASCAL_LIB_DIR"
else
    PASCAL_LIB_ROOT="$(mktemp -d)"
    trap 'rm -rf "$TEST_HOME" "$PASCAL_LIB_ROOT"' EXIT
fi
PASCAL_LIB_DIR="$PASCAL_LIB_ROOT/pascal"
export PASCAL_LIB_DIR
export PSCAL_LIB_DIR="$PASCAL_LIB_DIR"
mkdir -p "$PASCAL_LIB_ROOT"
cp -R "$VENDOR_LIB/." "$PASCAL_LIB_ROOT/"

if grep -q '^SDL:BOOL=ON$' "$SCRIPT_DIR/../build/CMakeCache.txt" 2>/dev/null; then
    SDL_ENABLED=1
else
    SDL_ENABLED=0
fi

if [ "${RUN_SDL:-0}" != "1" ] && [ "$SDL_ENABLED" -eq 1 ]; then
    export SDL_VIDEODRIVER=${SDL_VIDEODRIVER:-dummy}
    export SDL_AUDIODRIVER=${SDL_AUDIODRIVER:-dummy}
fi

if has_ext_builtin_category "$PASCAL_BIN" sqlite; then
    PASCAL_SQLITE_AVAILABLE=1
else
    PASCAL_SQLITE_AVAILABLE=0
fi

if has_ext_builtin_category "$PASCAL_BIN" graphics; then
    PASCAL_GRAPHICS_AVAILABLE=1
else
    PASCAL_GRAPHICS_AVAILABLE=0
fi

# The HTTP/API builtins are core VM builtins (not ext-builtins), so they do not
# show up in --dump-ext-builtins. Probe them directly: a minimal pscal-core build
# compiled without libcurl reports "this build omits libcurl-based networking"
# when HttpSession is called, and exits non-zero. A build with curl runs it.
probe_http_available() {
    local probe_src probe_err
    probe_src=$(mktemp)
    probe_err=$(mktemp)
    cat > "$probe_src" <<'PROBE'
program HttpProbe;
var s: integer;
begin
  s := HttpSession();
  HttpClose(s);
end.
PROBE
    set +e
    in_time "$PASCAL_BIN" --no-cache "$probe_src" >/dev/null 2>"$probe_err"
    local rc=$?
    set -e
    rm -f "$probe_src"
    if [ $rc -eq 0 ] && ! grep -q 'omits libcurl-based networking' "$probe_err"; then
        rm -f "$probe_err"
        return 0
    fi
    rm -f "$probe_err"
    return 1
}

if probe_http_available; then
    PASCAL_HTTP_AVAILABLE=1
else
    PASCAL_HTTP_AVAILABLE=0
fi

if details=$(run_pascal_ext_builtin_dump pascal); then
    harness_report PASS "pascal_ext_builtin_dump" "pascal --dump-ext-builtins validates structure"
else
    harness_report FAIL "pascal_ext_builtin_dump" "pascal --dump-ext-builtins validates structure" "$details"
fi

if details=$(pascal_cli_version); then
    harness_report PASS "pascal_cli_version" "pascal -v reports latest tag"
else
    harness_report FAIL "pascal_cli_version" "pascal -v reports latest tag" "$details"
fi

if details=$(pascal_cli_dump_ast_json); then
    harness_report PASS "pascal_cli_dump_ast_json" "pascal --dump-ast-json emits JSON"
else
    harness_report FAIL "pascal_cli_dump_ast_json" "pascal --dump-ast-json emits JSON" "$details"
fi

if details=$(pascal_cli_vm_trace); then
    harness_report PASS "pascal_cli_vm_trace" "pascal --vm-trace-head produces trace"
else
    harness_report FAIL "pascal_cli_vm_trace" "pascal --vm-trace-head produces trace" "$details"
fi

# A program that never ends must not keep the suite waiting.
run_time_limit_test() {
    local work rc=0
    work=$(mktemp -d)
    echo 'program Forever; begin while true do; end.' > "$work/Forever"
    (TEST_TIMEOUT=1; in_time "$PASCAL_BIN" "${PASCAL_ARGS[@]}" "$work/Forever") > "$work/out" 2>&1 || rc=$?
    if [ "$rc" -ne 124 ] || [ "$(cat "$work/out")" != "still running after 1 seconds" ]; then
        printf 'exit %s, output: %s\n' "$rc" "$(cat "$work/out")"
        rc=1
    else
        rc=0
    fi
    rm -rf "$work"
    return "$rc"
}

if details=$(run_time_limit_test); then
    harness_report PASS "pascal_time_limit" "A program that never ends is ended"
else
    harness_report FAIL "pascal_time_limit" "A program that never ends is ended" "$details"
fi

# A run-time error is told in a line or two; PSCAL_VM_DUMP=1 adds the state of the VM.
run_vm_dump_test() {
    local work rc=0
    work=$(mktemp -d)
    printf 'program Fails;\nbegin\n  writeln(1 div (ParamCount * 0))\nend.\n' > "$work/Fails"
    PSCAL_VM_DUMP= "$PASCAL_BIN" --no-cache "$work/Fails" > "$work/plain" 2>&1 || true
    PSCAL_VM_DUMP=0 "$PASCAL_BIN" --no-cache "$work/Fails" > "$work/off" 2>&1 || true
    PSCAL_VM_DUMP=1 "$PASCAL_BIN" --no-cache "$work/Fails" > "$work/dump" 2>&1 || true
    if [ "$(wc -l < "$work/plain")" -ne 2 ] || ! grep -q '^\[Error Location\].* Line: 3$' "$work/plain" ||
       ! cmp -s "$work/plain" "$work/off" || ! grep -q -- '--- VM Crash Context ---' "$work/dump"; then
        printf 'plain:\n%s\nwith 0:\n%s\nwith 1:\n%s\n' "$(cat "$work/plain")" "$(cat "$work/off")" "$(cat "$work/dump")"
        rc=1
    fi
    rm -rf "$work"
    return "$rc"
}

if details=$(run_vm_dump_test); then
    harness_report PASS "pascal_vm_dump" "A run-time error prints the VM's state only for PSCAL_VM_DUMP=1"
else
    harness_report FAIL "pascal_vm_dump" "A run-time error prints the VM's state only for PSCAL_VM_DUMP=1" "$details"
fi

if details=$(python3 "$SCRIPT_DIR/compiler/pascal/run_compiler_tests.py"); then
    harness_report PASS "pascal_compiler_suite" "Pascal compiler regression suite"
else
    harness_report FAIL "pascal_compiler_suite" "Pascal compiler regression suite" "$details"
fi

shopt -s nullglob
for src in "$SCRIPT_DIR"/Pascal/*; do
    test_name=$(basename "$src")
    if [[ "$test_name" == *.* ]]; then
        continue
    fi
    run_pascal_fixture "$test_name"
done
shopt -u nullglob

# The binary finds <dir above it>/lib/pascal, from any directory. Only for this
# repo's own build: the umbrella's iOS flavour maps host paths.
run_unit_beside_binary_test() {
    local prefix work out rc=0
    prefix=$(mktemp -d)
    work=$(mktemp -d)
    mkdir -p "$prefix/bin" "$prefix/lib/pascal"
    cp "$PASCAL_BIN" "$prefix/bin/pascal"
    cat > "$prefix/lib/pascal/besideunit.pl" <<'EOF'
unit besideunit;
interface
    function BesideValue: integer;
implementation
    function BesideValue: integer;
    begin
        BesideValue := 42;
    end;
end.
EOF
    cat > "$work/main.pas" <<'EOF'
program main;
uses besideunit;
begin
    writeln(BesideValue);
end.
EOF
    out=$(cd "$work" && env -u PASCAL_LIB_DIR -u PSCAL_LIB_DIR "$prefix/bin/pascal" --no-cache main.pas 2>&1) || rc=$?
    rm -rf "$prefix" "$work"
    if [ "$rc" -ne 0 ] || [ "$out" != "42" ]; then
        printf 'exit %s, output: %s\n' "$rc" "$out"
        return 1
    fi
}

if [ ! "$PASCAL_BIN" -ef "$SCRIPT_DIR/../build/pascal" ]; then
    harness_report SKIP "pascal_unit_beside_binary" "A unit in lib/pascal above the binary is found" "needs this repo's own build"
elif details=$(run_unit_beside_binary_test); then
    harness_report PASS "pascal_unit_beside_binary" "A unit in lib/pascal above the binary is found"
else
    harness_report FAIL "pascal_unit_beside_binary" "A unit in lib/pascal above the binary is found" "$details"
fi

# pascal --bundle writes the program as one executable: this binary with the
# program's bytecode after it. The copy runs from another directory with no
# source and no unit search path, takes every word as a parameter (options too),
# passes halt's code on, and coerces an Integer argument for a Real parameter as
# a compiled run does (nothing parsed in front of it supplies the types), and
# passes an `array of const` (its TVarRec records are pooled constants). Not in
# the iOS flavour, where --bundle is refused.
run_bundle_test() {
    local work rc=0 out expected bundle_err
    work=$(mktemp -d)
    mkdir -p "$work/src" "$work/elsewhere"
    cat > "$work/src/bundleunit.pl" <<'PAS'
unit bundleunit;
{ An interface variable and a try in a unit: the compiler enters both the
  variable and the exception globals in its global table, with no DEFINE in the
  code, so the bundle has to carry them (PSB3 GVAR). }
interface
var
    Calls: integer;
function Twice(n: integer): integer;
function Safe(n: integer): integer;
implementation
function Twice(n: integer): integer;
begin
    Calls := Calls + 1;
    Twice := n * 2;
end;
function Safe(n: integer): integer;
begin
    try
        if n < 0 then raise 'negative';
        Safe := n;
    except
        Safe := 0;
    end;
end;
end.
PAS
    cat > "$work/src/bundled.pas" <<'PAS'
program bundled;
uses bundleunit, SysUtils;
var
    i: integer;
procedure ShowReal(x: real);
begin
    writeln(x:0:1);
end;
procedure Show(const Args: array of const);
begin
    writeln(Length(Args), ': ', Format('%d %s %.1f', Args));
end;
begin
    writeln('params ', ParamCount);
    for i := 1 to ParamCount do
        writeln('[', ParamStr(i), ']');
    writeln(Twice(21));
    writeln(Safe(-1), ' ', Safe(5), ' calls ', Calls);
    ShowReal(2);
    Show([Twice(4), 'ab', 2.5]);
    if (ParamCount > 0) and (ParamStr(1) = 'stop') then
        halt(3);
end.
PAS
    if ! bundle_err=$(cd "$work/src" && in_time "$PASCAL_BIN" --bundle bundled.pas -o "$work/bundled" 2>&1); then
        rm -rf "$work"
        if printf '%s' "$bundle_err" | grep -q 'not available in the iOS app'; then
            echo "SKIP"
            return 0
        fi
        printf 'pascal --bundle failed: %s\n' "$bundle_err"
        return 1
    fi
    mv "$work/bundled" "$work/elsewhere/copy"
    rm -rf "$work/src"
    out=$(cd "$work/elsewhere" && env -u PASCAL_LIB_DIR -u PSCAL_LIB_DIR ./copy -v "two words" 2>&1) || rc=$?
    expected=$'params 2\n[-v]\n[two words]\n42\n0 5 calls 1\n2.0\n3: 8 ab 2.5'
    local issues=()
    if [ "$rc" -ne 0 ] || [ "$out" != "$expected" ]; then
        issues+=("exit $rc, output:\n$out")
    fi
    rc=0
    (cd "$work/elsewhere" && ./copy stop >/dev/null 2>&1) || rc=$?
    if [ "$rc" -ne 3 ]; then
        issues+=("halt(3) gave exit $rc")
    fi
    rm -rf "$work"
    if [ ${#issues[@]} -ne 0 ]; then
        printf '%s\n' "${issues[@]}"
        return 1
    fi
}

if ! details=$(run_bundle_test); then
    harness_report FAIL "pascal_bundle" "pascal --bundle writes a program that runs as one file" "$details"
elif [ "$details" = "SKIP" ]; then
    harness_report SKIP "pascal_bundle" "pascal --bundle writes a program that runs as one file" "--bundle is not available in this build"
else
    harness_report PASS "pascal_bundle" "pascal --bundle writes a program that runs as one file"
fi

if details=$(run_cache_staleness_test); then
    harness_report PASS "pascal_cache_staleness" "Cache invalidation honours matching timestamps"
else
    harness_report FAIL "pascal_cache_staleness" "Cache invalidation honours matching timestamps" "$details"
fi

if details=$(run_cache_record_local_test); then
    harness_report PASS "pascal_cache_record_local" "Record and interface locals load from the cache"
else
    harness_report FAIL "pascal_cache_record_local" "Record and interface locals load from the cache" "$details"
fi

if details=$(python3 "$TESTS_DIR/tools/programs.py" "$PASCAL_BIN" "$TESTS_DIR/programs.txt" 2>&1); then
    harness_report PASS "pascal_programs" "Programs of several files print what programs.txt says, from the cache too ($details)"
else
    harness_report FAIL "pascal_programs" "Programs of several files print what programs.txt says, from the cache too" "$details"
fi

# Without PSCAL's own units every program that uses them fails, so the first line has to say what is missing.
run_missing_library_test() {
    local work out
    work=$(cd "$(mktemp -d)" && pwd -P)
    mkdir "$work/bin"
    # Beside itself, in ../lib, a copy finds no units.
    cp "$PASCAL_BIN" "$work/bin/pascal"
    printf 'program m;\nuses sysutils, classes;\nbegin\n  writeln(QuotedStr(%s));\nend.\n' "'text'" > "$work/m.pas"
    out=$(cd "$work" && env -u PSCAL_LIB_DIR HOME="$work" PASCAL_LIB_DIR="$work/nowhere" "$work/bin/pascal" --no-cache m.pas 2>&1) || true
    rm -rf "$work"
    if [ "$out" = "'text'" ]; then
        echo "SKIP"
    elif [ "$(printf '%s\n' "$out" | head -n 2)" != "Warning: unit 'SysUtils' not found, nor any other of PSCAL's own units. Looked in:
  - $work/nowhere (directory not found)" ] ||
        [ "$(printf '%s\n' "$out" | grep -c "Set PASCAL_LIB_DIR to the folder that has them")" -ne 1 ]; then
        printf '%s\n' "$out"
        return 1
    fi
}

if ! details=$(run_missing_library_test); then
    harness_report FAIL "pascal_missing_library" "Without PSCAL's units the first message says so, and where they were looked for" "$details"
elif [ "$details" = "SKIP" ]; then
    harness_report SKIP "pascal_missing_library" "Without PSCAL's units the first message says so, and where they were looked for" "the units are installed on this machine"
else
    harness_report PASS "pascal_missing_library" "Without PSCAL's units the first message says so, and where they were looked for"
fi

harness_summary "Pascal"
if harness_exit_code; then
    exit 0
fi
exit 1
