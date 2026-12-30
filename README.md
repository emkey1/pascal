# pascal

The **Pascal** front end for the **PSCAL** VM. It parses Pascal source into the
shared PSCAL AST, which the shared bytecode compiler lowers and the PSCAL VM
runs.

Pascal carries no VM or code generator of its own. It builds against
[`pscal-core`](https://github.com/emkey1/pscal-core), pulled in automatically via
CMake `FetchContent`, so building this repo on its own fetches and builds the
shared core.

## Build

```sh
cmake -S . -B build      # fetches and builds pscal-core, then pascal
cmake --build build -j
./build/pascal program.pas
```

Pascal source files in the corpus and examples are stored without a `.pas`
suffix; the compiler runs them either way.

A plain configure gives `RelWithDebInfo` (`-O2 -g`). Pass
`-DCMAKE_BUILD_TYPE=Debug` for a debugger or a sanitizer, or `Release` for `-O3`
with no debug info. A build directory keeps the type it was first configured
with.

## Install

```sh
cmake --install build --prefix /usr/local
```

This puts the `pascal` binary in `<prefix>/bin`, its library units in
`<prefix>/lib/pascal`, the example programs in
`<prefix>/share/pascal/examples`, and the language docs in
`<prefix>/share/doc/pascal`. The fetched dependency (pscal-core) declares no
install rules, so only Pascal's own artifacts are installed.

## Running programs

```sh
pascal prog.pas                 # compile (cached) and run
pascal --native prog.pas        # translate to C, compile, run that
pascal --bundle prog.pas -o prog   # one executable, the bytecode inside
pascal --build prog.pas -o prog    # one executable, the C translation inside
```

- `--no-cache` compiles fresh and neither reads nor writes the bytecode cache
  (`~/.pscal/bc_cache`); `--prune-cache` removes entries whose source is gone.
- `-O0` turns off the compiler's and the VM's optimizations (debugging, A/B
  timing) and implies `--no-cache`. They are on by default: the VM fuses
  common instruction runs into 43 superinstructions when a program loads,
  takes fast paths for loops and element access, and keeps small records on
  a per-thread free list.
- `--native` translates the program to C, compiles it with the system C
  compiler (`$PSCAL_CC`, else `$CC`, else `cc`) and runs that, cached in
  `~/.pscal/native_cache`. If a step fails it runs in the VM, with a notice.
  It needs the VM's headers, which the umbrella build of
  [PSCAL](https://github.com/emkey1/pscal) provides and installs to
  `<prefix>/lib/pscal-native`; a build of this repository alone runs the
  program in the VM.
- `--bundle` writes a copy of the `pascal` binary with the bytecode appended,
  instead of running it. The copy needs no compiler and no library units at run
  time, and takes the program's arguments. `--build` also puts in the
  program translated to C (a C compiler is needed to build it, not to run it;
  no `-O0` yet). This is for distribution, not source protection: strings in
  the program stay readable. On macOS the appended data leaves the code
  signature invalid under strict checks; the file runs, but it cannot be
  re-signed or notarized. Not available in the iOS app. See
  [bundled executables](https://github.com/emkey1/pscal/blob/main/Docs/bundled_executables.md).
- `--deny LIST` refuses builtins of these effect classes: `io`, `net`,
  `proc`, `clock`, `random`, `ext`, `sys`, `all`; a refused call stops the
  program with one line naming it. `--fx-record FILE` and `--fx-replay FILE`
  record the results of effectful builtins and replay them.
- `--explore=FILE` writes every step of the compile (tokens, trees, bytecode)
  as JSON and exits; `--step=FILE` and `--step-from=FILE` run the program one
  stop at a time, writing the VM's state as JSON (see pscal-core's
  `src/vm/step.h`).
- `--dump-ast-json`, `--dump-bytecode`, `--dump-bytecode-only` and
  `--vm-trace-head=N` show the tree, the bytecode or the first N instructions.
- `--ext FILE` loads more built-in functions from a shared library, and
  `--dump-ext-builtins` lists the optional ones that this build has.
- `--verbose` says whether the program was compiled or its kept bytecode used.
- With `PSCAL_VM_DUMP=1` in the environment, a run-time error also shows the
  VM's state: the instructions before it, and the stack.

`-h` or `--help` prints every option, and `-v` or `--version` the version.

## Test

The conformance corpus and the compiler regression suite live in
[`tests/`](tests/) and run under CTest:

```sh
ctest --test-dir build --output-on-failure
```

The suite is self-contained: the `.pas` corpus (`tests/Pascal`), the compiler
cases (`tests/compiler/pascal`), the shared harness and CLI fixtures
(`tests/tools`), and the sample data
(`tests/data`) are all vendored beside the runner.

You can also run it directly against any binary by pointing `PASCAL_BIN` at it
(this is how the umbrella build exercises the same corpus):

```sh
PASCAL_BIN=./build/pascal tests/run.sh
```

A minimal core build ships SDL, SQLite, networking, and graphics rendering off.
The runner detects those capabilities at startup and skips the fixtures that
need them (the SDL and screen-size demos, the SQLite smoke test, and the socket
test), so a default clone reports those as skipped rather than failed. Set
`RUN_SDL=1` or `RUN_NET_TESTS=1` to opt those back in when the underlying
support is present.

## Examples

Runnable programs live in [`examples/`](examples/), split into a `base/` set of
console and language programs and an `sdl/` set of graphics demos:

```sh
./build/pascal examples/base/hello
```

## Docs

In-depth language documentation is in [`docs/`](docs/):

- [`pascal_overview.md`](docs/pascal_overview.md): a tour of the language and toolchain
- [`pascal_language_reference.md`](docs/pascal_language_reference.md): the full language reference
- [`pascal_closures_for_dummies.md`](docs/pascal_closures_for_dummies.md): a guide to closures in Pascal
