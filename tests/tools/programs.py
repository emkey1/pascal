#!/usr/bin/env python3
"""Runs the programs of a table, most of them of several files, and compares what they print.

  programs.py PASCAL TABLE [--write] [NAME...]

A program begins with `=== NAME  what it is about`. Parts begin with `--- `:

  --- ua.pas     a file; it stays for the programs below until another of its name takes its place
  --- in         what the program reads
  --- out        what it prints
  --- messages   what it prints to standard error, but for the place in the bytecode where it stopped
  --- exit 1     its exit status, when that is not 0

The file above `in` and `out` is the program. It runs three times: without the cache, then twice with a cache of its
own, so that the last run loads what the second one saved. If it compiles, it also runs as one file that --bundle
writes, which has no source to look into. All must print the same; messages of the compiler are compared for the
first only. An escape character is written `^[`. A line that begins with `# ` above the first
part of a program is a remark. A program that needs the network is left out where PASCAL was built without libcurl.
--write puts what PASCAL prints now into the table: read the difference before you keep it.
"""
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

LIMIT = float(os.environ.get("TEST_TIMEOUT", "25"))
RESULTS = ("out", "messages", "exit")
NO_NETWORK = "this build omits libcurl-based networking"


class Program:
    def __init__(self, heading, files):
        self.heading, self.files, self.main = heading, dict(files), None
        self.name = heading.split()[1]
        self.input, self.results = "", {}


def read(path):
    """The table's lines without the results, with each Program where its results belong."""
    layout, files, program, part = [], {}, None, None
    with open(path, encoding="utf-8") as table:
        lines = table.read().split("\n")[:-1]
    for line in lines:
        if line.startswith("=== "):
            program, part = Program(line, files), None
            layout.append(line)
        elif line.startswith("--- "):
            part = line[4:]
            word = part.split()[0]
            if word in RESULTS:
                if program not in layout:
                    layout.append(program)
                program.results[word] = part[5:] if word == "exit" else ""
            else:
                layout.append(line)
                if part != "in":
                    files[part] = program.files[part] = ""
                    program.main = part
        elif part is None:
            layout.append(line)
        elif not line and part.split()[0] in RESULTS:
            part = None
            layout.append(line)
        elif part in ("out", "messages"):
            program.results[part] += line + "\n"
        else:
            layout.append(line)
            if part == "in":
                program.input += line + "\n"
            else:
                program.files[part] += line + "\n"
                files[part] = program.files[part]
    return layout


def run(pascal, program):
    with tempfile.TemporaryDirectory(prefix="pascal_program.") as folder:
        for name, text in program.files.items():
            with open(os.path.join(folder, name), "w", encoding="utf-8") as source:
                source.write(text)
        home = os.path.join(folder, "home")
        os.mkdir(home)
        runs = []

        def call(command):
            return subprocess.run(command, cwd=folder, input=program.input.encode(), env=dict(os.environ, HOME=home),
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=LIMIT)
        try:
            for command in ([pascal, "--no-cache", program.main], [pascal, program.main], [pascal, program.main], ["./one"]):
                if command == ["./one"]:
                    made = call([pascal, "--bundle", program.main, "-o", "one"])
                    if made.returncode and (runs[0][1] or b"not available" in made.stderr):
                        break
                done = call(command)
                messages = done.stderr.decode("utf-8", "replace").replace(folder + "/", "").splitlines(True)
                runs.append((done.stdout.decode("utf-8", "replace").replace("\x1b", "^["), done.returncode,
                             re.sub(r"(?m)^(\[\w+ Location\]) Offset: \d+, ", r"\1 ", "".join(messages))))
        except subprocess.TimeoutExpired:
            return {"out": "", "messages": "[no end after %g seconds]\n" % LIMIT}
        except OSError as error:
            runs.append(("", error.errno, "%s\n%s" % (error, made.stderr.decode("utf-8", "replace"))))
    results = {"out": runs[0][0]}
    if runs[0][2]:
        results["messages"] = runs[0][2]
    if runs[0][1]:
        results["exit"] = str(runs[0][1])
    for again, way in zip(runs[1:], ("with an empty cache", "with the cache", "as one file")):
        if again[:2] != runs[0][:2]:
            results["messages"] = "[%s it ended with status %d:]\n%s%s" % ((way, again[1]) + again[::2])
            break
    return results


def text_of(results):
    lines = []
    for part in RESULTS:
        if part == "exit" and part in results:
            lines.append("--- exit " + results[part])
        elif part in results:
            text = results[part]
            lines += ["--- " + part] + (text[:-1] if text.endswith("\n") else text).split("\n") * bool(text)
    return "\n".join(lines)


def main():
    pascal, path = os.path.abspath(sys.argv[1]), sys.argv[2]
    write, wanted = "--write" in sys.argv[3:], [name for name in sys.argv[3:] if name != "--write"]
    layout = read(path)
    programs = [entry for entry in layout if isinstance(entry, Program) and (not wanted or entry.name in wanted)]
    with ThreadPoolExecutor(max(2, min(8, os.cpu_count() or 2))) as pool:
        results = list(pool.map(lambda program: run(pascal, program), programs))
    tried = [(program, got) for program, got in zip(programs, results) if NO_NETWORK not in got.get("messages", "")]
    if write:
        for program, got in tried:
            program.results = got
        with open(path, "w", encoding="utf-8") as table:
            for entry in layout:
                table.write((text_of(entry.results) if isinstance(entry, Program) else entry) + "\n")
        return 0
    wrong = 0
    for program, got in tried:
        if text_of(program.results) != text_of(got):
            wrong += 1
            print("%s\n%s\ngot:\n%s" % (program.heading, text_of(program.results), text_of(got)))
    left_out = len(programs) - len(tried)
    print("%d programs, %d wrong%s" % (len(programs), wrong, ", %d left out without a network" % left_out if left_out else ""))
    return 1 if wrong or not programs else 0


sys.exit(main())
