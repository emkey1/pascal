# Pascal Overview

### Front End
The Pascal front end tokenises source text with a hand‑written lexer that recognises keywords such as `begin`, `record`, `set`, `while` and `writeln`【F:src/Pascal/lexer.c†L10-L33】. The parser builds an abstract syntax tree (AST) for programs, units, and type declarations, supporting constructs like enums and records.

### Bytecode Compiler
The compiler walks the AST and emits bytecode instructions into a `BytecodeChunk`. It maintains scope information for locals, loop handling, and constant pools【F:src/compiler/compiler.c†L1-L72】.

### Virtual Machine
The VM is a stack-based bytecode virtual machine. It provides helper routines for stack management and debugging and integrates with built‑in procedures through a dispatch table【F:src/vm/vm.c†L1-L78】【F:src/backend_ast/builtin.c†L35-L77】.

## The Language

Pscal implements a substantial subset of classic Pascal:

* **Basic types** – integers (`ShortInt` through `Int64`), real numbers (`Single`, `Double`, `Extended`), boolean, char, string, enumerations, sets and records.
* **Control flow** – `if`, `case`, `for`, `for … in` over an array, set or string, `while`, `repeat…until`, `break`, and `goto` (labels are declared per routine and cannot be targeted from other procedures).
* **Operators** – arithmetic/logic expressions plus compound assignments (`+=`, `-=`) that expand to in-place addition or subtraction.
* **Subroutines** – functions and procedures with local variables and parameters; a parameter may have a default value (`Times: Integer = 1`).
* **Free Pascal conveniences** – `AnsiString` as a name for `string`, `Pred` and `Succ`, value typecasts such as `Integer('A')` and `Char(65)`, and SysUtils conversions (`StrToInt`, `StrToIntDef`, `StrToFloat`, `FloatToStr`, …). Object Pascal (`class`, `object`, properties, generics, operator and routine overloading) is deliberately left out.
* **Units** – separate compilation modules that export types, variables and routines.
* **Targeted syntax extensions** – Delphi-style `for var i := ...`, record-field `for rec.field := ... do` loop control variables, implicit multi-statement `case` branches without mandatory `begin ... end`, `inherit BaseRecord;` record embedding with promoted base fields and methods, and anonymous `function`/`procedure` literals inside routines for closure-style callback construction.
* **Threading and Synchronization** – `spawn` starts a parameterless procedure in a new thread and returns its id; `join` waits for that thread to finish. The front end also accepts `spawn(procedure begin ... end)` as a parameterless anonymous-procedure shorthand inside routines, reusing the same closure-capture machinery as nested procedures. Prefer `CreateThread(@Proc, arg)` and `WaitForThread(t)` when you need to pass a pointer argument; `WaitForThread` returns `0` on success and clears the stored status so idle workers can be reused immediately. The `Threading` unit adds helpers such as `ThreadOptionsNamed('worker')` and `ThreadOptionsQueue('queue')` so Pascal code can forward names or queue-only flags to `ThreadSpawnBuiltin`/`ThreadPoolSubmit` (`ThreadPoolSubmit('delay', 10, ThreadOptionsQueue('queue'))`); `SpawnBuiltinNamed` and `PoolSubmitNamed` pass the builtin no arguments, so they suit only builtins that take none, alongside simple wrappers like `ThreadStatsCount` or `ThreadStatusOk` for asynchronous monitoring (`ThreadStatsCount` counts thread-pool workers only, not threads made with `BeginThread`, `CreateThread` or `spawn`). `mutex` and `rcmutex` create standard or recursive mutexes and return ids, while `lock`, `unlock`, and `destroy` manage their lifecycle.

Examples (paths are in this repository, `examples/base/`; in the PSCAL
umbrella they are under `components/pascal/examples/base/`)
- `examples/base/ThreadsProcPtrDemo` is a compact demonstration of:
  - Procedure/function pointers (including indirect calls), and
  - `CreateThread(@Worker, argPtr)`/`WaitForThread(t)` passing a pointer argument.
- `examples/base/ClosureSafeCapture` walks through a mini league table
  where nested procedures track team scores inside the defining scope.
- `examples/base/ClosureEscapeError` registers a delayed callback that
  captures a routine's locals. It used to be refused with a closure-escape
  error; it now compiles and runs, since captured variables move to the heap
  and live as long as the closure.
- `examples/base/ClosureEscapingWorkaround` shows the older way around that
  error: boxing the payload on the heap and passing it to a global handler
  instead of capturing local variables. Capturing the locals directly now
  works too.
- `examples/base/GoStyleClosureInterfaceDemo` shows how closures, embedded
  records, `myself`, and interface boxing fit PSCAL's composition-first OO
  direction.
- [`pascal_closures_for_dummies.md`](pascal_closures_for_dummies.md), beside
  this file, collects the current closure rules, anonymous routine literal
  support, receiver conventions, and interface/record interaction in one
  practical guide.

Example programs (the examples in this document are in
`examples/base/docs_examples`):

```pascal
program Demo;
uses MathLib, StringUtil;
var
  r: real;
begin
  r := ArcSin(0.5);
  writeln('ArcSin(0.5)=', r:0:4);
  writeln(ReverseString('pscal'));
end.
```

### Records and Sets Example

```pascal
program RecordsSets;

type
  Day = (Mon, Tue, Wed, Thu, Fri, Sat, Sun);
  DaySet = set of Day;
  Person = record
    name: string;
    busy: DaySet;
  end;

var
  p: Person;
  d: Day;
begin
  p.name := 'Alice';
  p.busy := [Mon, Wed];
  for d := Mon to Sun do
    if d in p.busy then
      writeln(p.name, ' is busy on ', d);
end.
```

### Interfaces and Virtual Dispatch

Interfaces capture the receiver pointer and a method table so concrete records
can be passed around abstractly. Every method the interface names must exist on
the record; `virtual` is allowed but not required, and a plain method dispatches
through the interface the same way. During compilation
`validateInterfaceImplementation` checks that the target record provides each
of them, so a cast fails at compile time when a method is missing (`Record 'ty'
is missing virtual method 'a' required by interface 'ia'`) rather than at run
time.【F:src/compiler/compiler.c†L1860-L1963】 The
code generator then emits `CALL_HOST HOST_FN_BOX_INTERFACE`, passing the class
and interface names so `vmHostBoxInterface` can box the receiver and initialise
its table; subsequent calls dispatch through
`HOST_FN_INTERFACE_LOOKUP`/`vmHostInterfaceLookup` using the stored slot
indices.【F:src/compiler/compiler.c†L8000-L8066】【F:src/vm/vm.c†L2990-L3247】

```pascal
program InterfaceDemo;

type
  ILogger = interface
    procedure Log(const msg: string);
  end;

  TConsoleLogger = record
    procedure Log(const msg: string); virtual;
  end;

procedure TConsoleLogger.Log(const msg: string);
begin
  writeln('[console] ', msg);
end;

var
  logger: ILogger;
  concrete: ^TConsoleLogger;
begin
  new(concrete);
  logger := ILogger(concrete);
  logger.Log('ready');
end.
```

Running the program prints the log message instead of the boxed receiver pointer:

```
[console] ready
```

An interface method may be a function (`function Name: string;`). A method
promoted by `inherit` satisfies an interface (`IGreeter(childPtr)` with the
method declared in `TBase`). A pointer to a derived record assigns to a pointer
to its base record (`b := c`). Converting a record *value* to an interface
(`g := v`) boxes a copy: changing `v` afterwards does not change what `g` calls.

### Interface assertions

Boxed interface values retain the identity of the concrete record they wrap.
You can recover the underlying receiver (or fail fast) with the new assertion
syntax:

```pascal
var
  logger: ILogger;
  concrete: ^TConsoleLogger;
begin
  new(concrete);
  logger := ILogger(concrete);
  concrete := logger as TConsoleLogger; { ends the program if the receiver is not TConsoleLogger }
  concrete^.Log('asserted receiver');
end.
```

`expr as TRecord` and `expr is TRecord` are both an assertion, not a test: each
gives the receiver pointer when the record matches (`is` gives the pointer, not
a Boolean), and a mismatch ends the program with `Interface assertion expected
'ty' but receiver is 'tx'`, even inside `try`. There is no way to ask "is it a
TRecord?" without stopping. `as` takes the record's name, not its pointer type
(`i as PX` is refused). The parser lowers them into assertion nodes, the
compiler emits `HOST_FN_INTERFACE_ASSERT`, and `vmHostInterfaceAssert` compares
the stored class identity before handing the receiver back to Pascal code.【F:src/Pascal/parser.c†L3755-L3787】【F:src/compiler/compiler.c†L6863-L6903】【F:src/vm/vm.c†L3250-L3325】

## Builtins

Builtins are implemented in C and exposed to Pascal through a lookup table【F:src/backend_ast/builtin.c†L35-L176】. They cover:

* **Math** – `abs`, `cos`, `sin`, `tan`, `exp`, `ln`, `sqrt`, `sqr`, `round`, `trunc`.
* **Strings** – `length`, `copy`, `pos`, `chr`, `ord`, `inttostr`, `formatfloat`, `realtostr`, `upcase`.
* **I/O** – `readln`, `writeln`, `readkey` (optional char parameter), `halt`, `gotoxy`, `whereX`, `textcolor`.
* **Files & streams** – `assign`, `reset`, `rewrite`, `close`, `eof`, memory stream helpers (`mstreamcreate`, `mstreamloadfromfile`, `mstreamsavetofile`, `mstreambuffer`, `mstreamappendbyte`, etc.).
* **Random numbers** – `randomize`, `random`.
* **System utilities** – `paramcount`, `paramstr`, `exit`, `ioresult`.
* **DOS compatibility** – directory and environment calls (`dosFindfirst`, `dosGetenv`, ...).
* **Free Pascal System routines** – `Concat`, `Lo`/`Hi`, `HexStr`/`BinStr`, `Frac`, `Assert`, `RunError`, `Eoln`/`SeekEof`/`SeekEoln`, `Seek`/`FilePos` on typed files, `GetMem`/`FreeMem`/`FillChar`, `GetTickCount64`, the bit routines (`PopCnt`, `SwapEndian`, `Bsf*`, `Bsr*`, `Rol*`, `Ror*`, `Sar*`), `BeginThread` and the `Interlocked*` atomics, and the Strings unit's PChar routines (`StrLen`, `StrCopy`, `StrComp`, …). They are Pascal's own: the other front ends do not see them. The language reference gives each one's meaning.

Example:

```pascal
program Randomize;

var
  n: integer;
begin
  randomize;
  n := random(10) + 1;
  writeln('Random number: ', n);
end.
```

## Included Units

### StringUtil
Provides simple string helpers such as reversing text【F:lib/pascal/stringutil.pl†L1-L28】.
Using it together with `StrUtils` is fine: `ReverseString` behaves the same
either way.

* `ReverseString(s: string): string` – returns the characters of `s` in reverse order.

Example:
```pascal
program ReverseWord;

uses StringUtil;
begin
  writeln(ReverseString('hello'));  // olleh
end.
```

### Base64
Implements Base64 encoding and decoding【F:lib/pascal/base64.pl†L1-L155】.

* `EncodeStringBase64(s: string): string`
* `DecodeStringBase64(s: string): string`

### CalculateArea
Provides geometry helpers【F:lib/pascal/calculatearea.pl†L1-L31】.

* `RectangleArea(len, width: real): real`
* `CircleArea(radius: real): real`
* `TriangleArea(side1, side2, side3: real): real` – uses Heron’s formula.

### CRT
ANSI terminal control compatible with Turbo Pascal’s CRT unit【F:lib/pascal/crt.pl†L26-L57】.

* Screen and cursor routines: `ClrScr`, `GotoXY`, `ClrEol`, `Window`, `WhereX`, `WhereY`.
* Text attributes: `TextColor`, `TextBackground`, `TermBackground`, `NormVideo`, `HighVideo`, `LowVideo`, `InvertColors`, `BoldText`, `BlinkText`.
* Miscellaneous: `Delay`, `Beep`, `KeyPressed`, `SaveCursor`, `RestoreCursor`.

### Dos
Provides DOS‑style file and environment operations by wrapping builtins【F:lib/pascal/dos.pl†L1-L66】.

* `findFirst(Dir): string` gives the first name in a directory and
  `findNext: string` the next, `''` at the end, in the directory's own order
  (not sorted), subdirectories included, `.` and `..` left out. These are the
  same built-ins as SysUtils' `FindFirst`/`FindNext` (also reachable as
  `dosFindfirst`, `dosGetenv` and the like). Free Pascal's
  `FindFirst(Path, Attr, SearchRec)` form is refused with a compile error: the
  unit declares `SearchRec`, but no routine takes it.
* `getFAttr(Path)`: 16 for a directory, 0 otherwise, also for a missing path.
* `mkDir(Dir)`, `rmDir(Dir)`
* `getEnv(Name): string`
* `getDate(Year, Month, Day, DayOfWeek)`, `getTime(Hour, Minute, Second, Sec100)`, all `Word` variables
* `exec`

### MathLib
Compatibility shim for math routines【F:lib/pascal/mathlib.pl†L1-L80】.

- MathLib now forwards to VM builtins for all functions, keeping existing
  programs that `uses MathLib;` working without modification.
- Prefer calling the builtins directly in new code: `arctan`, `arcsin`,
  `arccos`, `cotan`, `power`, `log10`, `sinh`, `cosh`, `tanh`, `max`, `min`,
  `floor`, `ceil`.

Provided wrappers:
- Trigonometry: `ArcTan`, `ArcSin`, `ArcCos`, `Cotan`
- Exponentials: `Power` (always a Real: `Power(2, 10)` is 1024.0), `Log10`, `Sinh`, `Cosh`, `Tanh`
- Helpers: `Max`, `Min`, `Floor`, `Ceil`

Helpers exported by MathLib for common constants:
- `PiValue`, `EValue`, `Ln2Value`, `Ln10Value`, `TwoPiValue`, `PiOver2Value`

### mylib
Example user unit exporting a record type and routines【F:lib/pascal/mylib.pl†L1-L40】.

* `Greet(name: string)` – prints `Hello, <name>!`
* `Add(a, b: integer): integer`
* `GetPi: real`
* `TPerson` record and `GlobalCounter` variable

### SysUtils
Common utility routines【F:lib/pascal/sysutils.pl†L1-L132】.

* `UpperCase`, `LowerCase`, `AnsiUpperCase`, `AnsiLowerCase` (ASCII letters, as Free Pascal with no widestring manager), `AnsiSameText`, `AnsiSameStr`, `Trim` (every character up to a blank goes, tabs and line ends included), `QuotedStr` (doubles a quote inside: `QuotedStr('it''s')` is `'it''''s'`), `AnsiQuotedStr(S, QuoteChar)`
* `TStringArray` (`array of string`, what `S.Split` returns)
* `StrToInt`, `StrToInt64`, `StrToFloat` (raise on text that is not a number), `StrToIntDef`, `StrToInt64Def`, `StrToFloatDef`, `TryStrToInt`, `TryStrToInt64`, `TryStrToFloat`, `FloatToStr`
* `FileExists` (False for a directory, as in Free Pascal), `DirectoryExists`, `DeleteFile`, `GetTempDir`
* `IntToHex`, `BoolToStr`/`StrToBool`, `SameText`, `SameValue`, `IsZero`, `IsNaN`, `IsInfinite`, `CurrToStr`/`StrToCurr`
* Dates and times: `Now`, `Date`, `Time`, `EncodeDate`/`DecodeDate`, `EncodeTime`/`DecodeTime`, `DayOfWeek`, `DateToStr`, `TimeToStr`, `DateTimeToStr`, `FormatDateTime`, `GetLocalTime`

Example:
```pascal
program CheckFile;

uses SysUtils;
begin
  if FileExists('data.txt') then
    writeln(UpperCase('file found'))
  else
    writeln(UpperCase('file not found'));
end.
```

```
% pascal CheckFile
FILE NOT FOUND
% touch data.txt
% pascal CheckFile
FILE FOUND
```

### Math, StrUtils, md5 and Strings

Free Pascal's units of these names: Math (`ArcTan2`, `Hypot`, `IntPower`, `Log2`, `LogN`, `Sign`, `EnsureRange`, `InRange`, `CompareValue`, `RandomRange`, `MinValue`/`MaxValue`, `Sum`, `Mean`, `Variance`, `StdDev`, angle conversions and more), StrUtils (`Numb2USA`, `ReverseString`, `DupeString`, `LeftStr`, `RightStr`, `PosEx`, `ReplaceStr`, `ExtractWord`, `IntToRoman` and the rest of its string routines), md5 (`MD5String`, `MD5File`, `MD5Print`, `MD5Match`) and Strings (the PChar routines, which are built in). The language reference lists them in full.

## Summary
Pscal offers a Pascal environment with a modular architecture, a rich set of builtins, and reusable units for console I/O, math, string handling and system access. These tools make it suitable both for educational purposes and for experimenting with Pascal‑like language design.

For a complete language specification, see
[`pascal_language_reference.md`](pascal_language_reference.md).
For closure-heavy or interface-heavy Pascal code, see
[`pascal_closures_for_dummies.md`](pascal_closures_for_dummies.md) and the
`examples/base/GoStyleClosureInterfaceDemo` example (the PSCAL umbrella's
`Docs/go_style_closure_interface_demo.md` walks through it).
