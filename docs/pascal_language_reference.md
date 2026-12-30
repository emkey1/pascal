# Pascal Language Specification

### **Introduction and Design Philosophy**

This document specifies the Pascal-like language, a front end for the PSCAL virtual machine (VM). The language is designed to offer a classic, Pascal-style syntax for developers, particularly those familiar with Turbo Pascal or Delphi. It compiles down to the same bytecode as the C-like front end, allowing for a choice of syntactic flavors while targeting a single, unified runtime environment.

The language is strongly typed and emphasizes readability and structured programming. It supports a variety of traditional Pascal features, including a robust type system with records, arrays, enums, sets, and pointers, as well as a modular programming system using units.

### **Lexical Structure**

#### **Comments**

* **Brace-delimited comments:** Start with `{` and end with `}`. These can be nested.
* **Parenthesis-star comments:** Start with `(*` and end with `*)`. These can also be nested.
* **Single-line comments:** Start with `//` and extend to the end of the line.

A program's own routine always replaces a builtin of the same name. When that name is a standard Pascal or Free Pascal System routine (`Length`, `Copy`, `WriteLn`, `Round` and the like), the compiler warns, since replacing one is usually a mistake. Replacing a builtin that only PSCAL has (`Factorial`, `Fibonacci` and so on) is silent: a Free Pascal program can't know about those names.

Comments may also carry simple directives. Placing `override builtin` inside a comment immediately before or on the same line as a routine declaration tells the compiler that the upcoming user-defined routine intentionally replaces a builtin, which silences the warning. For example:

```pascal
function Length(const S: string): Integer; // override builtin length
```

Free Pascal's conditional compilation works as in Free Pascal: `{$IFDEF Name}`, `{$IFNDEF Name}`, `{$IF Expression}`, `{$ELSEIF Expression}`, `{$ELSE}`, `{$ENDIF}` (or `{$IFEND}`), `{$DEFINE Name}` and `{$UNDEF Name}`, also written `(*$...*)`. `{$IF}` takes integers, `not`, `and`, `or`, `xor` (on the bits, as in Free Pascal: `(5 xor 1) = 4`; a truth value is 1, so `not` and these also work on conditions), comparisons, arithmetic (`shl` and `shr` included), `defined(Name)`, `undefined(Name)`, `SizeOf` of a standard type (`{$if sizeof(Pointer)=8}`; `SizeOf(Integer)` is 4, as in the program), and integer constants the program declared above it. The symbols a Free Pascal 3.2.2 compiler defines are defined: `FPC`, `VER3`, `VER3_2`, `VER3_2_2`, `FPC_VERSION` (3), `FPC_RELEASE` (2), `FPC_PATCH` (2), `FPC_FULLVERSION` (30202), `CPU64`, `ENDIAN_LITTLE`, `UNIX` and the host's (`DARWIN` or `LINUX`, `CPUAARCH64` or `CPUX86_64`), and also `PSCAL`. Text in a branch that is off is not compiled, and line numbers in messages stay those of the source. Comments nest, as in Free Pascal's default mode (`{ a { b } c }` is one comment), in a branch that is off too, so a directive inside a comment there is part of the comment. PSCAL's own `#ifdef` lines still work too.

Free Pascal's assertion switch is honoured: `{$C+}` or `{$ASSERTIONS ON}` turns `Assert` on from that point, `{$C-}` or `{$ASSERTIONS OFF}` turns it off. Off is the default, as in Free Pascal, and an `Assert` written while assertions are off is not compiled at all, so its arguments are not evaluated. Other `{$...}` directives are ignored.

The directive works with `//`, `{ ... }`, or `(* ... *)` comment styles. If you omit the identifier after `override builtin`, the next builtin routine that would have generated an override warning is silenced. Supplying an identifier (case-insensitive) restricts suppression to that specific routine name.

#### **Keywords**

The following are reserved keywords and cannot be used as identifiers:

* `and`, `array`, `as`, `begin`, `break`
* `case`, `const`, `continue`, `div`, `do`, `downto`
* `else`, `end`, `enum`, `except`, `false`, `finally`, `for`, `forward` (only as the directive after a routine's header; elsewhere, as in Free Pascal, it is a name: `function Forward: string`), `function`, `goto`
* `if`, `implementation`, `in`, `inline`, `initialization`, `interface`, `is`, `join`, `label`
* `mod`, `nil`, `not`
* `of`, `on`, `or`
* `pointer`, `procedure`, `program`
* `raise`, `read`, `readln`, `record`, `repeat`
* `set`, `shl`, `shr`, `spawn`
* `then`, `to`, `true`, `try`, `type`
* `unit`, `until`, `uses`
* `var`, `while`, `with`, `write`, `writeln`, `xor`

`interface` both starts a unit's public part and an interface type
(`ILogger = interface ... end`). `out`, `inherit`, `myself`, `virtual`,
`Result` and `Self` are not reserved: a program may use them as names, though
`myself` inside a method and `Result` inside a function mean the receiver and
the result, and `Self` inside a method is the receiver itself (`myself^`).

#### **Identifiers**

Identifiers are used for the names of variables, functions, types, and other program elements. They must begin with a letter or an underscore (`_`) and can be followed by any number of letters, digits, or underscores. Identifiers are case-insensitive.

#### **Literals**

* **Integer Literals:** Can be decimal (e.g., `123`), hexadecimal (e.g., `$7B`), binary (`%1111011`) or octal (`&173`), as in Free Pascal.
* **Real Literals:** Written with a decimal point (e.g., `3.14`) and may include an exponent (e.g., `1.23E-4`).
* **Character Literals:** A single character enclosed in single quotes (e.g., `'a'`). Character codes can also be specified using a `#` followed by an integer (e.g., `#65` for 'A'). As in Turbo and Free Pascal, a caret before a character gives the control character: `^I` is `#9` (Tab), `^M` is `#13`, `^[` is `#27` (Escape), `^@` is `#0`. The character must follow the caret directly, and a letter must stand alone. Like `#nn`, these join adjacent string literals (`'line'^M^J`). A caret where a type is expected (`type PT = ^T;`) is still a pointer type.
* **String Literals:** A sequence of characters enclosed in single quotes (e.g., `'hello'`). To include a single quote within a string, it must be doubled (e.g., `'It''s a string'`). A backslash is an ordinary character, as in Free Pascal: `'a\n'` is three characters. Write control characters as `#10`, `^J` and the like (`'line one'#10'line two'`). (Before build 35, PSCAL read C-style escapes such as `\n` inside string literals.)
* **`#0` and strings:** A PSCAL string cannot hold `#0`: its text ends there. A
  lone `#0` `Char` is fine (`c := #0`, `if c = #0`), and so is `#0` in an
  `array of Char`, a `PChar` buffer or memory set with `FillChar`. A literal of
  more than one character that contains `#0` (`'a'#0'b'`, `#0#1`) is a compile
  error. At run time, adding a `#0` character to a string (`s + #0`),
  `s[i] := #0` and `StringOfChar(#0, n)` with `n > 0` stop the program with
  `a string cannot hold #0 in PSCAL...`. Keep binary data in an array of `Byte`
  or `Char`.
* **Arrays of `Char` as text:** An `array[...] of Char` with one dimension is
  text wherever a string is wanted, as in Free Pascal. `c := 'abc'` fills it:
  what is too long is cut, and the elements left over become `#0`. Its text, up
  to the first `#0`, can be written, compared, joined with `+`, assigned to a
  string and passed for a `string` parameter or to routines such as `Pos` and
  `UpperCase`. `Length`, `Low`, `High` and `SizeOf` tell about the array.

### **Data Types**

The language supports a variety of built-in data types:

| Keyword | VM Type | Description |
| :--- | :--- | :--- |
| `ShortInt` | `TYPE_INT8` | 8-bit signed integer. |
| `SmallInt` | `TYPE_INT16` | 16-bit signed integer. |
| `Integer`, `LongInt` | `TYPE_INT32` | 32-bit signed integer, as in Free Pascal. |
| `Int64` | `TYPE_INT64` | 64-bit signed integer. |
| `Byte` | `TYPE_BYTE` | 8-bit unsigned integer. |
| `Word` | `TYPE_WORD` | 16-bit unsigned integer. |
| `Cardinal`, `LongWord`, `DWord` | `TYPE_UINT32` | 32-bit unsigned integer. |
| `QWord`, `UInt64` | `TYPE_UINT64` | 64-bit unsigned integer. |
| `PtrInt`, `SizeInt`, `NativeInt` | `TYPE_INT64` | Free Pascal's pointer-sized signed integer, 64-bit here. |
| `PtrUInt`, `SizeUInt`, `NativeUInt` | `TYPE_UINT64` | Free Pascal's pointer-sized unsigned integer, 64-bit here. |
| `Single` | `TYPE_FLOAT` | 32-bit floating-point number. |
| `Real`, `Double` | `TYPE_DOUBLE` | 64-bit floating-point number. |
| `Extended` | `TYPE_LONG_DOUBLE` | The machine's longest real: the same as a `Double` on a Mac, an iPhone or an iPad, about 19 digits on x86-64 Linux and 34 on ARM Linux. A number in the program's text, or a constant without a type, that is given to an `Extended`, or calculated or compared with one, has all its digits. It is written with a `Double`'s 17 digits at most. |
| `Currency` | `TYPE_CURRENCY` | Free Pascal's fixed-point money type: a 64-bit count of ten-thousandths. `+`, `-`, `*` and comparisons are exact, `/` gives a `Double`, `Round` and `Trunc` are exact, and `Write`/`Str` print it as fpc does. A product out of range is a run-time error rather than fpc's wrapped value. |
| `PChar`, `PAnsiChar` | `TYPE_POINTER` | `^Char` used as a C string; see "PChar" below. |
| `Char`, `AnsiChar` | `TYPE_CHAR` | One byte, 0..255. `Chr` takes 0..255: `Chr(300)` is `#44` (wrapped), and under `{$R+}` it raises `ERangeError`, as does `Succ` of `#255`. Writing a character 128..255 (alone or in a string that is not UTF-8) to a terminal draws it through code page 437, so a DOS-era program's boxes show (`Chr(219)` is a block); to a file, or to standard output sent to a pipe or a file, it is the byte itself, as in Free Pascal. |
| `String`, `AnsiString` | `TYPE_STRING` | Dynamic-length or fixed-length string. A plain `string` is a `ShortString` (at most 255 characters), as in Free Pascal's default mode, unless `{$H+}`, `{$LONGSTRINGS ON}` or `{$mode delphi}` is given; with one of them it is an `AnsiString`. `AnsiString` is always the long string, and `RawByteString` and `UTF8String` are other names for it; `ShortString` is `String[255]`. `s[0]` is the length byte, a `Char`: `s[0] := Chr(n)` sets the length, and characters a shorter length cuts off come back with a longer one, as in a `ShortString`. A length past the characters the string has held is refused. A `Char` passed for a `string` parameter is a one-character string. `SizeOf` of a `string[N]` is N+1. A string cannot hold `#0` (see "`#0` and strings" above). |
| `UnicodeString`, `WideString` | `TYPE_UNICODE_STRING` | A string of Unicode characters: `Length` and `s[i]` count characters, where a `String` counts the bytes of its UTF-8 text. A text in the program with characters beyond ASCII is a `UnicodeString`, so `Length('é')` is 1, and 2 once it is in a `String` variable. |
| `WideChar`, `UnicodeChar` | `TYPE_WIDECHAR` | One Unicode character: `'é'` or `'€'` in the program's text, `WideChar($20AC)`, and `s[i]` of a `UnicodeString`. `Ord` gives its number. It goes into any string, a `Char` goes into it, and `Read` takes one from UTF-8 text. `SizeOf` is 2, as in Free Pascal, and so many bytes it takes in a record, a typed file and under `Move`. A character past U+FFFF, which has no place in 2 bytes, is written as U+FFFD there. |
| `Boolean` | `TYPE_BOOLEAN` | `True` or `False`. `Write` and `WriteLn` print `TRUE` and `FALSE` (upper case, right-justified in a field width). |
| `Text`, `File` | `TYPE_FILE` | Represents a file handle. A plain `File` is untyped; see "Untyped files" under Built-in Functions. |
| `Thread` | `TYPE_THREAD` | A handle identifying a VM thread. |
| `MStream` | `TYPE_MEMORYSTREAM` | A dynamic in-memory stream of bytes. |

Each of Free Pascal's other type names above is that name only while the program declares no type of its own by it. `packed` and `bitpacked` before `record`, `array`, `set` or `file` are accepted: they change only how Free Pascal lays a value out in memory, never what it holds (see `SizeOf` of a record below for the layouts).

PSCAL Pascal has no classes, `object` types or generics. A `class` or `object` type, a generic type (`TList<T> = ...`, `specialize`) and the units built on them (`Generics.Collections`, `Generics.Defaults`, `fgl`, `Contnrs`, `Rtti`) are refused at compile time, with that reason. A record can have methods. A unit name may be dotted, and Delphi's `System.` prefix is dropped (`System.SysUtils` is `SysUtils`).

Integer arithmetic wraps on overflow, and a value too large for the variable
it is stored in is cut to fit, silently, as in Free Pascal by default. Free Pascal's
checks turn that into an exception, as it does on a 64-bit target:

* `{$R+}` (`{$RANGECHECKS ON}`): a value stored into an ordinal variable,
  passed for an ordinal value parameter or returned as an ordinal result must
  be in its type (`Byte`, `Word`, `LongInt`, `Cardinal`, `QWord`, a subrange of
  numbers, characters or an enumeration), or `ERangeError` is raised. So does
  `Inc`, `Dec` or `Chr` out of the type, and `Succ` or `Pred` out of the type of
  what it is given (`Succ(s)` with 5 in an `s: 1..5`), and a bound of a `for`
  loop that runs. An explicit cast (`Byte(300)`) is not checked.
* `{$Q+}` (`{$OVERFLOWCHECKS ON}`): an `Int64` or `QWord` `+`, `-`, `*`, `Inc`
  or `Dec` that overflows raises `EIntOverflow`. Integer arithmetic is worked
  out in 64 bits, so `MaxInt + 1` is 2147483648 there, and stored into a
  `LongInt` it is a range error, not an overflow. An operand that is a 64-bit
  constant (`High(Int64)`, `9223372036854775807`, a constant declared as one)
  makes the operation an `Int64` one, so `High(Int64) + one` overflows.

Each switch holds from where it is written to where it is turned off
(`{$R-}`, `{$Q-}`) or the end of the file, so a routine that relies on
wrapping (a hash, a random generator) can turn them off around itself. A
`try` catches these exceptions like any other; with none open the program ends
with the value and the range, and its exit status is Free Pascal's runtime
error number (201 for a range check, 215 for an overflow, 200 for a division
by zero, 217 for any other unhandled exception). A program that uses SysUtils
reports it as Free Pascal does, as an unhandled exception, on standard error:
`An unhandled exception occurred (line L):` and then `ERangeError: Range check
error`, with exit status 217 whatever the error (PSCAL gives the source line
where Free Pascal gives a code address). Whatever the switches,
integer `div` and `mod` by zero raise `EDivByZero`, and an array index or a
string index out of bounds `ERangeError`.

A string's index runs 1 to its length, that of a literal too
(`'0123456789ABCDEF'[n + 1]`). A `string[N]` or `ShortString` (a plain
`string` without `{$H+}`) also has the characters past its length, up to its
size, as its buffer, as in Free Pascal: `s[i]` past the length can be read and
written, writing one leaves the length alone, and `s[0] := Chr(n)` then takes
it in (`for i := 1 to 5 do s[i] := ...; s[0] := #5`). A position the string has
never held cannot be taken in, since a PSCAL string cannot hold `#0`: that
`s[0] := Chr(n)` is an error. Under `{$H+}` with `{$R+}`, a string is an
`AnsiString` and `s[0]`, or `s[i]` past the length, raises `ERangeError`.

`Read` and `Val` take an integer as an `Int64` (a `QWord` for an unsigned
variable) and store the variable's bits, as Free Pascal does: `300` read into
a `Byte` is 44 and `99999999999` into a `LongInt` 1215752191. A number past
that, or a minus sign before an unsigned variable's number, is error 106
(`Val` reports the position). `{$R+}` does not check what `Read` stores.

**I/O checks.** `{$I+}` (`{$IOCHECKS ON}`) is on unless switched off, as in Free
Pascal: when `Reset`, `Rewrite`, `Append`, `Close`, `Rename`, `Erase`, `Seek`,
`FilePos`, `FileSize`, `Eof`, `Eoln`, `BlockRead`, `BlockWrite`, `MkDir`,
`ChDir`, `RmDir`, a `Read` or `ReadLn`, or a `Write` or `WriteLn` (to the
screen too) fails, the program ends with `Runtime error N (line L): text` and
exit status N, or, in a `try`, raises `EInOutError` with Free Pascal's text
(`File not found`) and the number in `ErrorCode`. The numbers are Free
Pascal's, not the system's: 2 for a missing file or directory, 3 for `ChDir`
to a missing directory, 5 for access denied (a directory where a file is
wanted, `MkDir` of one that exists), 102 for a file never assigned, 103 for
a file that is not open (`Close(Output)` closes the screen until
`Rewrite(Output)`), 106 for input that is not a number. Under `{$I-}` the
error waits in `IOResult` instead, which reading clears, and until then every
I/O call does nothing, as in Free Pascal: `Eof` and `Eoln` answer `True`,
`FilePos` and `FileSize` 0, a `Read` empties its variables and a `Write`
writes nothing. A switch holds from where it is written, so the usual form
works:

```pascal
{$I-}
Reset(F);
{$I+}
if IOResult <> 0 then ...
```

`Write` and `WriteLn` write each argument before they work out the next, as
in Free Pascal, so `WriteLn('x=', F(1))` prints `x=` before anything `F`
writes, and `WriteLn(IOResult)` after a failed `WriteLn` part prints nothing:
read `IOResult` into a variable first.

**PChar.** A `PChar` is a `^Char` read as a C string, up to its `#0`. A PChar into
a string pins the string, so writing through it changes the string; a PChar into
an array of `Char` steps over its elements. `p[i]`, `Inc`/`Dec`, `p + n`,
`q - p`, `PChar(x)`, `p := 'text'`, `s := p`, `s + p`, `p = s`, `Write(p)` and
`Length(p)` work as in fpc, and PChar and string parameters convert into each
other. A PChar may step before or past its string; reading or writing through it
there is the error. A PChar over anything else has no characters: `PChar(@Q)` of a
`QWord`, which Free Pascal reads as the number's bytes, is an error to index or to
write. The Strings unit's routines are built in, with or without
`uses Strings`: `StrLen`, `StrPas`, `StrCopy`, `StrPCopy`, `StrLCopy`,
`StrPLCopy`, `StrCat`, `StrComp`, `StrIComp`, `StrLComp`, `StrLIComp`, `StrEnd`,
`StrScan`, `StrPos`, `StrUpper`, `StrLower`, `StrNew`, `StrAlloc` and
`StrDispose`. These routines are Pascal's only; the other front ends keep the
names for their own use.

`ThreadSpawnBuiltin` and `ThreadPoolSubmit` expose the VM's worker pool directly.  The standard `Threading` unit provides small helpers so you can forward thread names or queue-only flags without hand-crafting records.  `SpawnBuiltinNamed(Builtin, Name)` and `PoolSubmitNamed(Builtin, Name)` wrap `ThreadSpawnBuiltin` and `ThreadPoolSubmit` with a thread name, but pass the builtin no arguments, so they suit only builtins that take none (`PoolSubmitNamed('delay', 'queue')` stops with `Delay requires an integer argument`). For a builtin that takes arguments, put them before the options record: `ThreadPoolSubmit('delay', 10, ThreadOptionsQueue('queue'))`.  Additional wrappers such as `ThreadStatusOk(t, true)` and `ThreadStatsCount` mirror the VM builtins for checking results and sampling pool metrics.

### **Variables and Constants**

#### **Variable Declarations**

Variables must be declared in a `var` block before they are used. The syntax is:

```pascal
var
  identifier_list: type;
```

**Example:**

```pascal
var
  x, y: integer;
  name: string;
  isFinished: boolean;
```

#### **Constant Declarations**

Constants are declared in a `const` block. Their values must be known at compile time.

```pascal
const
  MAX_SIZE = 100;
  PI = 3.14159;
  GREETING = 'Hello';
```

A set constant may be built from others with `+`, `-` and `*`
(`HexDigits = Digits + ['a'..'f', 'A'..'F']`). A typed constant has its declared
type in expressions: with `const BigP: QWord = 9223372036854775783`,
`BigP - 1 + (BigP - 1)` is QWord arithmetic, as in Free Pascal, and
`X: Double = 3` is a real.

A constant may use `High` and `Low` of an enumeration or a standard ordinal type
(`High(Integer) div 4`); they have Free Pascal's ranges, so `High(LongInt)` is
2147483647, `High(Int64)` 9223372036854775807 and `High(QWord)`
18446744073709551615.

A constant may be built from earlier constants with the arithmetic operators,
`+` on strings, `High` and `Low`, `Ord`, `Length` of a string constant and `SizeOf` of a type (`IntBytes = SizeOf(LongInt)`) (`Limit = N * 2 + 1`, `Both = Greeting + ',
world'`). `High` of a constant array is not constant (`Constant 'h' must be
compile-time evaluable`); write the number.

Whole-number constants are computed exactly, and the result has the type its value
needs, as in Free Pascal: `High(Int64) + 1` is the QWord 9223372036854775808. `Abs`,
`Sqr`, `Succ`, `Pred`, `Trunc` and `Round` of a constant are constants too, and so are
`Succ` and `Pred` of an enumeration member or a Boolean. A division by zero in a
constant is a compile error (`Division by zero in constant expression`); one in a
statement stops the program when it is reached, with exit status 200.

Assigning to an untyped constant (`K := 6`) is the compile error `Cannot assign
to constant 'K'`. A typed constant declared outside a routine
(`T: Integer = 7;`, `A: array[1..2] of Integer = (1, 2);`) is writable storage,
as in Free Pascal's default `{$J+}`: `T := 8` changes it. A typed constant
declared inside a routine cannot be assigned (a compile error); Free Pascal
keeps such a constant's value between calls and PSCAL does not, so use a
global variable for that.

### **Expressions and Operators**

The language supports a standard set of operators with Pascal-like precedence.

| Precedence | Operator | Description |
| :--- | :--- | :--- |
| 1 | `@`, `not` | Address-of, Logical NOT |
| 2 | `*`, `/`, `div`, `mod`, `and`, `shl`, `shr` | Multiplicative operators |
| 3 | `+`, `-`, `or`, `xor` | Additive operators |
| 4 | `=`, `<>`, `<`, `<=`, `>`, `>=`, `in` | Relational operators |
| 5 | `?:` | Ternary conditional operator extension |

`and` and `or` stop at the first operand that decides the result, as in Free
Pascal's default: `(p <> nil) and (p^.v = 1)` is safe. `not` on an integer
flips every bit (`not 5` is -6). `div` truncates toward zero and `mod` takes
the sign of the left operand (`-7 div 2` is -3, `-7 mod 2` is -1).

`shl` and `shr` work as in Free Pascal on a 64-bit target. A left operand of
32 bits or fewer is shifted as a 32-bit value (a Byte or Word as a Cardinal, a
ShortInt or SmallInt as a Longint) and an Int64 or QWord as a 64-bit one; the
shift count is taken modulo that width, and `shr` always shifts zeros in, so
`Longint($FCD3FDE0) shr 3` is `$1F9A7FBC`, and for a Longint variable `I`
holding 1, `I shl 63` is `$80000000` (-2147483648). Shift an `Int64(1)` or a
QWord to reach the upper 32 bits (`QWord(1) shl 63` is 9223372036854775808).
`not` of a typecast constant is folded to an Int64 constant, or a QWord one
for a QWord cast, as Free Pascal folds it: `(not QWord(0)) shl K` shifts 64
bits and `not QWord(0)` is 18446744073709551615.
As in Free Pascal, `+`, `-`, `*`, `div`, `mod` and unary minus give an Int64
when their operands are narrower, so `(I + J) shr 1` shifts 64 bits even for
two Longints. A shift of two constants is done in 64 bits too: `1 shl 63` is
`$8000000000000000` (-9223372036854775808 as an Int64) and `-16 shr 2` is
4611686018427387900.

A leading sign belongs to the first factor, as in Free Pascal: `-X and 255` is
`(-X) and 255`, not `-(X and 255)`. ISO Pascal applies the sign to the whole
term; the two readings differ only for `and`, `shl` and `shr`.

A routine kept in a variable, a record field or an array element of a
procedure type is called with its arguments after it (`Ops[i](a, b)`,
`P^(x)`) and passed as it is to a procedure-type parameter (`Apply(Table[i].F,
3)`). A procedure type's parameters may share a type (`function(a, b:
Integer): Integer`). An argument whose procedure type takes a different number
of parameters or gives a different result is refused. A field of a procedure
type is called like a method, `T[i].Fn(5)`, or by its bare name inside `with
T[i] do`; a variable of one, even one named like a built-in (`Pred`), is
called through. A typed constant or variable may start out holding routines
(`Ops: array[1..2] of TF = (@Add, @Sub)`, an array indexed by an enumeration, `array[TState] of THandler = (@OnIdle, @OnWord)`, or a record constant with an `Fn:
@Add` field); it is filled in when the program starts. A procedure type
`is nested` takes nested routines that reach their enclosing routines'
variables, and in `{$mode delphi}` and `{$mode macpas}` a routine's bare name
passed for a procedure-type parameter (`Apply(Square, 3)`) passes the routine,
as `@Square` does. A function that returns a routine of the parameter's type,
passed as `MakeStep` or `MakeStep()`, is called and its result passed, as in
Free Pascal.

Compound assignments combine arithmetic with assignment. The parser recognises
`+=` and `-=` and lowers them to `lhs := lhs + rhs` and `lhs := lhs - rhs`
respectively. The left-hand side is a number or a set (`days += [Tue]` is
`Include(days, Tue)`).

Operands and arguments are evaluated left to right: `writeln(G(), ' ', G())`
calls the first `G` first.

A function may be called as a statement, its result discarded, as Free
Pascal's default mode allows: `InterlockedIncrement(v);`, `st.Pop;`.

The front end also supports a C-style ternary conditional expression as an
extension:

```pascal
result := score > 0 ? 'win' : 'loss';
```

This is not standard Pascal syntax, but it is accepted by the current front
end. The condition is evaluated first, followed by either the `then` or `else`
expression.

#### Value typecasts

`TypeName(value)` converts one value to a standard type, as in Free Pascal:

```pascal
i := Integer('A');     // 65: any ordinal value to an integer type
c := Char(66);         // 'B'
b := Byte(300);        // 44: a narrower integer type wraps
ok := Boolean(1);      // True for any value other than 0
r := Double(3) / 2;    // 1.5: a number to a real type
d := TDay(1);          // an enumerated type takes an ordinal
```

The target is an integer type (`ShortInt`, `SmallInt`, `Integer`, `LongInt`,
`Int64`, `Byte`, `Word`, `Cardinal`, `QWord` and their other spellings), `Char`,
`Boolean`, a real type or one of the program's enumerated types. The value is
an ordinal (integer, `Char`, `Boolean` or enumerated); a real type also takes
any number, and `Single(d)` rounds it to a Single. A real does not cast to an ordinal type: `Integer(3.7)` is a
compile error, and `Trunc` or `Round` says which way to round. A string is not
cast either: `StrToInt` and `IntToStr` convert it. A typecast takes exactly one
value and is a value itself, not something to assign to. A constant may use one
(`Tenth = Single(0.1)`).

### **Statements**

* **Assignment Statement:** `variable := expression;`
* **Compound Statements:** A sequence of statements enclosed between `begin` and `end`.
    The front end also accepts inline local declarations as statements inside a
    compound block:
    ```pascal
    begin
      var ready: boolean;
      ready := true;
    end;
    ```
* **`with` Statements:** Standard Pascal-style record-field shorthand.
    ```pascal
    with moves[idx] do
    begin
      fromRow := r;
      toRow := tr;
    end;
    ```
    Inside the `with` body, a name that is a field of the target record means
    the field, also when a variable of the same name is in scope, as in Free
    Pascal, and also when it is named like a constant, a type, a routine or a
    builtin (a field `Min`, `Max` or `Abs` is the field).
    Record methods may also be called without repeating the target expression.
    A routine without a name that is written inside the body does not see the
    fields: name the record in there (`p := procedure begin Writeln(r.a) end`).
    `with (i as TRec)^ do` works over an interface assertion.
    The target is worked out once, when the `with` starts: in
    `with pts[i] do begin Inc(i); x := 100 end` the element changed is the
    one `i` named on entry, as in Free Pascal, and in `with p^ do` the record is
    the one `p` pointed to then, whatever the body assigns to `p`. An element
    of a dynamic array stays the same one too when the body, or a routine it
    calls, gives the array another value or another length.
* **`if` Statements:**
    ```pascal
    if condition then
      statement
    else
      statement;
    ```
* **`while` Loops:**
    ```pascal
    while condition do
      statement;
    ```
* **`for` Loops:**
    ```pascal
    for loop_variable := start_value to end_value do
      statement;

    for loop_variable := start_value downto end_value do
      statement;
    ```
    The front end also supports Delphi-style inline loop variables inside
    procedures and functions (not in the main program block, where it is a
    parse error that says so):
    ```pascal
    for var i := 0 to High(values) do
      statement;
    ```
    In this form, the loop variable is scoped to the loop and does not remain
    visible after the loop finishes.
    After a loop that runs to its end, an ordinary control variable holds the
    last value the loop used (3 after `for i := 1 to 3`; Free Pascal leaves it
    undefined). `break`, `goto` or an exception leaving the loop leaves it at
    the value it had then.
    The loop takes the values of the variable's type that lie between the bounds:
    with a `Byte`, `0 to 300` runs from 0 to 255, and `0 to n - 1` not at all when
    `n` is 0. (Free Pascal cuts the bounds to fit first, so 300 becomes 44 and -1
    becomes 255.) Under `{$R+}` a bound outside the type raises `ERangeError`,
    unless the loop wouldn't run anyway.
    As an extension, the control variable may also be a single record field
    selector whose base is a plain variable:
    ```pascal
    for cursor.Row := 1 to Height do
      statement;
    ```
    Only `recordVar.field` is accepted here; array elements, dereferences, and
    chained selectors are rejected. The selected field is treated as the loop
    control variable and is read-only within the loop body, just like a normal
    Pascal `for` variable.
* **`for` ... `in` Loops:**
    ```pascal
    for element in collection do
      statement;
    ```
    The loop variable takes each element of an array (fixed, dynamic or open,
    from its first index to its last), each character of a string, or each
    member of a set in ascending order. `break` and `continue` work as in any
    loop, and an empty collection runs the body no times.
    ```pascal
    for n in numbers do total := total + n;
    for c in 'pascal' do write(UpCase(c));
    for day in [Mon, Wed] do writeln(Ord(day));
    ```
    The loop variable is a declared variable of the element type (`for var` is
    not accepted here). An array is read in place, whether a variable, a
    field or an element (`grid[2]` goes through one row); one that is worked out, as
    `for s in Split(t)` and `for s in ['a', 'bc']`, is worked out once. Only one dimension
    is walked. A list in brackets is an array when the loop variable is a string, a real (and
    the list has a real in it), a record or a pointer, and a set otherwise. For a set, the loop variable is of an enumerated type, `Char`, `Boolean` or an integer type.
    A set type with a range (`set of 10..2000`) is walked over that range; a
    constructor (`[-5, 0, 400]`) over 0..255 widened to take in its constant
    members, so `-5` and `400` come round as themselves (Free Pascal warns
    and wraps them into 0..255). A constructor whose members span more than
    65536 values is a compile error: use an array constant for numbers that
    far apart. A string or a set is taken once, before the first round: what
    the body does to it changes nothing for the loop, as in Free Pascal. The
    elements of an array are read as the loop comes to them, up to the index
    that was its last at the start, so a change to a later element is seen;
    a body that shortens the array ends in a run-time error there.
    Anything other than an array, a set or a string after `in` is a compile
    error.
* **`repeat` Loops:**
    ```pascal
    repeat
      statement;
      ...
    until condition;
    ```
* **`case` Statements:**
    ```pascal
    case expression of
      constant_list: statement;
      ...
    else
      statement;
    end;
    ```
    As an extension, a case branch may contain multiple semicolon-separated
    statements without an explicit `begin ... end` wrapper:
    ```pascal
    case dir of
      North: nxt := cur; nxt.R := cur.R - 2;
      South: nxt := cur; nxt.R := cur.R + 2;
    end;
    ```
    This is parsed as though each branch body were wrapped in `begin ... end`.
    The standard explicit compound form remains valid and unchanged.
    Labels may be ranges (`1..9`, `'a'..'z'`) and lists; a branch may be
    empty (`3, 4: ;`); with no matching label and no `else`, nothing runs.
    As in Free Pascal, the selector may be a string, with string labels
    (`case s of 'one': ...; 'two': ...; end`).
* **`try` / `except`:**
    ```pascal
    try
      statement;
      ...
    except
      statement;
      ...
    end;
    ```
* **`raise`:** Signals an exception for the innermost enclosing `try` block. With none open, the program ends with the message.
* **`break`:** Exits the current loop.
* **`continue`:** Skips the remainder of the current iteration and proceeds to the next loop iteration.
* **Anonymous procedures in `spawn`:** As an extension, `spawn` may wrap a
  parameterless anonymous procedure literal inside parentheses:
  ```pascal
  tid := spawn(procedure
               begin
                 counter := counter + 1;
               end);
  ```
  The anonymous routine is lowered to a generated nested procedure, so it may
  capture outer-scope locals the same way other nested Pascal closures do.
  This form is currently supported only inside routines, not at top level
  (there it is the compile error `Anonymous spawn procedures are only
  supported inside routines`), and only for `procedure ... begin ... end`
  bodies with no explicit parameter list.
* **Anonymous routine literals:** As an extension, expression context may use
  anonymous `function` or `procedure` literals where a procedure-pointer or
  function-pointer value is expected:
  ```pascal
  Result := function(delta: integer): integer;
  begin
    Result := base + delta;
  end;
  ```
  These literals are lowered to generated nested routines and therefore share
  the same closure-capture semantics as named nested routines: every capture
  is by reference, also for a closure that outlives its routine. They are
  currently supported only inside routines, not at top level: one at the top
  of the main program is the compile error `Anonymous routine literals are
  only supported inside routines`. The `;` after
  the header is optional (`function(x: Integer): Integer begin ... end`).
  A call that returns a procedure value can be called at once
  (`Curry(9)(8)(7)`, `MakeG()()`), and `f := MakeG` calls `MakeG` when it is
  a parameterless function returning a procedure value.
  For compatibility, the parser also accepts Pascal `expr:width[:precision]`
  items inside `Format(..., [ ... ])` open-array argument lists. In that
  context the formatting still comes from the format string itself, so the
  underlying value is passed through unchanged.
  In `Write` and `WriteLn`, a width is a minimum, as in Free Pascal: a string
  longer than its width is written whole (`'Pascal':4` writes `Pascal`).
* **Label declarations:** `label StartPoint, Retry1;` — must appear before the first statement inside a routine or block. The main program may declare labels too, in its declarations before its `begin`.
* **`goto` Statements:** `goto StartPoint;` jumps to a label declared in the current routine.

#### Exceptions

The Pascal front end supports structured exception handling with `try` / `except`
and `raise`.

```pascal
function HasAnyMove(b: BoardType; player: ShortInt): Boolean;
begin
  try
    HasAnyMove := (GetAllMoves(b, player) <> nil);
  except
    HasAnyMove := false;
  end;
end;
```

Current semantics:

* `raise <expr>;` takes a string or char expression (a literal, a variable, a
  concatenation, a function result). Any other value, or an undeclared name,
  is a compile error.
* `raise EName.Create('text');` and `raise EName.CreateFmt('%d of %d', [a, b]);`
  raise with a name as well. PSCAL has no classes: `EName` is one of the
  standard Free Pascal names listed below, and only the name and the message
  travel with the exception (`raise ERangeError.Create('stack underflow')`
  keeps that message). A program cannot declare a name of its own; any other
  name, after `raise` or in an `on` handler, is a compile error. A plain
  `raise 'text'` goes by `Exception`.
* The names, each under the one after the arrow, as in Free Pascal:
  `EAbort`, `EConvertError`, `EFormatError`, `EInOutError`,
  `EFileNotFoundException`, `EDirectoryNotFoundException`, `EOSError`,
  `EHeapMemoryError`, `EExternal`, `EInvalidCast`, `EVariantError`,
  `EAssertionFailed`, `EAbstractError`, `EArgumentException`,
  `ENotSupportedException`, `ENotImplemented`, `EInvalidOperation`,
  `EListError`, `EStreamError` -> `Exception`; `EOutOfMemory`,
  `EInvalidPointer` -> `EHeapMemoryError`; `EIntError`, `EMathError`,
  `EAccessViolation`, `EStackOverflow`, `EControlC` -> `EExternal`;
  `EDivByZero`, `ERangeError`, `EIntOverflow` -> `EIntError`; `EInvalidOp`,
  `EZeroDivide`, `EOverflow`, `EUnderflow` -> `EMathError`;
  `EArgumentOutOfRangeException`, `EArgumentNilException` ->
  `EArgumentException`; `EStringListError` -> `EListError`; `EFCreateError`,
  `EFOpenError`, `EReadError`, `EWriteError` -> `EStreamError`.
* `on E: EName do ...` takes the exception when `EName` is its name or a name
  above it, as in Free Pascal (`EIntError` takes `ERangeError` and
  `EDivByZero`, `EMathError` takes `EOverflow`, `Exception` takes all). An
  except part may have several handlers, tried in order, and an `else` part
  for what none of them names; `on EName do` without a variable is allowed.
  An exception no handler names goes on to the next `try` out, and ends the
  program if there is none.
* In a handler, `E.Message` is the message and `E.ClassName` the name. `E`
  has no type a program can name, so it cannot be stored or passed on; copy
  what you need from it.
* A bare `raise;` inside a handler raises the exception being handled again,
  with its message. Inside `on E: X do`, a `try`/`except` within the handler
  does not change `E`, and a bare `raise;` after it still re-raises the
  handler's own exception.
* `try` handlers catch exceptions raised with Pascal `raise` in the same routine
  or in callees reached from the protected block. A raise leaves at once:
  nothing after it runs, in the routine that raised or in any caller on the
  way, until the handler. A `Write` or `WriteLn` prints nothing when one of
  its arguments raises: `writeln('v ', F(x))` does not print `v ` when `F`
  raises.
* `break`, `continue` and `exit` inside a `try` body act on the loop or the
  routine the `try` is in.
  That includes a routine of a unit: `raise`, `try`, `with` and `for` ... `in`
  work in a unit's routines as they do in a program's (SysUtils' `StrToInt`
  raises this way).
* A bare `try ... except ... end;` with no `on` takes every exception.
* `try ... finally ... end;` runs its second part whether or not the first
  raised, and does not catch: the exception goes on to the next `try` out.
  The second part may assign, call and use a `try` of its own while the
  exception passes, and it also runs when `exit`, `break` or `continue`
  leaves the first part. An exception raised in the second part replaces the
  one passing. A `Result` assigned there after `Exit(5)` in the first part is
  the value returned, as in Free Pascal. One `try` cannot have both an
  `except` and a `finally` part (a compile error); nest two `try`s.
* `EIntOverflow` (from `{$Q+}`) is under `EIntError`, as are `ERangeError`
  and `EDivByZero`; `EAssertionFailed`, `EAbort` and `EInvalidCast` are names
  too, and all of them are under `Exception`.
* The built-in run-time errors carry these messages: `ERangeError` `Range
  check error`, `EDivByZero` `Division by zero`, `EIntOverflow` `Arithmetic
  overflow`. `E.ClassName` is the exact name. `Succ` past the last value of
  an enumeration and `Pred` before the first raise `ERangeError` (`Range check
  error`), which a `try` catches; under `{$R+}` that includes
  `Succ(High(TEnum))`.
* A store refused by `{$R+}` leaves the variable as it was (`b := 300` into a
  Byte that held 10 leaves 10), and so does a refused `Inc` or `Dec`. A `for`
  control variable keeps the value it had when an exception left the loop.
* `Assert` is not an exception: a failed one ends the program (status 227)
  even inside `try`. A `continue` inside a `try` in a `repeat` goes to the
  `until` test. A bare `raise;` also works in an `except` part with no `on`.
* A `raise` that no open `try` catches ends the program where it is raised:
  `Unhandled exception: <message>` and the line go to standard error and the
  exit status is not zero. A `finally` part on the way out runs first. A
  `raise` in an `except` handler is outside that `try`, so it needs another
  one further out. A thread started with `CreateThread` is not covered by a
  `try` of the thread that started it: an exception its own code does not
  catch ends the whole program.
* `try` / `except` is language-level control flow. It should not be treated as a
  general catch-all for arbitrary VM/runtime faults such as every nil dereference
  or host-side runtime error.

#### Labels and `goto`

Labels let you mark positions inside a routine for `goto` statements. Declare
them near the top of the routine (or nested block) using a `label` section, then
attach the label with `LabelName:` immediately before a statement. `goto` may
target identifier-based labels or numeric labels, but the destination must live
inside the same procedure or function.

```pascal
procedure Scanner;
label Retry, Done;
var
  ch: Char;
begin
  Retry:
    Read(ch);
    if ch = '#' then
      goto Retry;
    if ch = '.' then
      goto Done;
    writeln('token=', ch);
    goto Retry;
  Done:
    writeln('scanner finished');
end;
```

Each label can be referenced more than once, but `goto` cannot cross routine
boundaries. Free Pascal's non-local goto, from a nested routine to a label of
an enclosing one, is a compile error that says so; raise an exception or
return a flag to unwind instead. A `goto` cannot jump out of a `try`
statement either (it would skip the `finally` part, or leave a handler's
exception pending), as in Free Pascal: that is the compile error `goto L
jumps out of a try statement`. Use `Exit`, `Break` or `Continue`, which run
the `finally` part.

### **Procedures and Functions**

* **Procedures:** Subroutines that do not return a value.
    ```pascal
    procedure MyProcedure(parameter_list);
    begin
      // procedure body
    end;
    ```
* **Functions:** Subroutines that return a value.
    ```pascal
    function MyFunction(parameter_list): return_type;
    begin
      // function body
      MyFunction := return_value; // or result := return_value
    end;
    ```

Functions may assign to either the function name or `Result`. Under `{$R+}`,
both `F := x` and `Result := x` are range-checked for a subrange result type.
Inside its body, a bare reference to the function's own name reads the result
so far, as in Free Pascal's default mode (`F := F * 2`); to recurse with no
arguments write `F()`. `Exit;` is also
supported for early return from the current routine, and `Exit(value);` may be
used inside functions as shorthand for assigning the return value and leaving
the routine immediately.

```pascal
function ParseOrDefault(const s: String): Integer;
begin
  if s = '' then
  begin
    Exit(0);
  end;
  ParseOrDefault := 42;
end;
```

A parameter may have a default value, and a call may then leave it off:

```pascal
procedure Greet(const Name: string; Times: Integer = 1; Mark: Char = '!');
...
Greet('Ada');            // Greet('Ada', 1, '!')
Greet('Ada', 3);         // Greet('Ada', 3, '!')
```

The default is a constant expression. It belongs to one value or `const`
parameter declared on its own (`A, B: Integer = 0` is an error, and so is a
default on a `var` or `out` parameter), and every parameter after the first
one with a default needs one too. Only trailing arguments can be left off.
When a routine has a `forward` declaration or a unit interface declaration,
write the defaults there; the body's header may repeat them or leave them out.
A procedure or function type may give defaults the same way
(`TLog = procedure(const S: string; Level: Integer = 1)`), and a call through
a variable, record field or array element of that type may then leave the
trailing arguments off. The routine stored in it does not lend its own
defaults: a call through a type without them takes every argument.

Parameters are passed by value (a copy, also of a static array or record),
`var` (by reference), `const` (by value, read-only) or `out`. An `out`
parameter behaves like `var`: the routine sees the value the caller's variable
already held, which is not cleared on entry. An integer value parameter holds
its argument in the parameter's own type: a `Byte` passed for a `QWord` or
`Integer` parameter is not a `Byte` inside the routine (`a := a * a` does not
wrap at 8 bits).

An open array parameter, `a: array of T` (with `var`, `const` or neither),
takes a static array of any bounds, a dynamic array, a function's array result
or an array constructor (`Sum3([5, -2, 99])`). Inside the routine it counts
from 0: `Low(a)` is 0, `High(a)` is `Length(a) - 1`, also for an
`array[-2..2]` passed in. A `var` open array writes to the caller's elements;
a by-value one is the routine's own copy, also of a dynamic array, so writing
to it leaves the caller's array as it was. (A parameter of a named dynamic
array type, `a: TIntArray`, shares the caller's array, as in Free Pascal.)

An untyped parameter, `var x`, `const x` or `out x` with no type, refers to
the caller's variable whatever its type, as in Free Pascal. A call passes a
variable (not a constant or an expression). Inside the routine `x` is used
only through a typecast, `LongInt(x)`, `TRec(x).a`, `TA(x)[i]` (to read or,
unless it is `const`, to assign), through `@x`, or as the buffer argument of
`Move`, `FillChar`, `BlockRead` or `BlockWrite`, or passed on to another
untyped parameter. Any other use is a compile error, and so is assigning
through a `const` one. A procedure or function type may declare untyped
parameters too (`TCmp = function(var a, b): Boolean`).

```pascal
procedure SwapBytes(var a, b; n: Integer);
var t: array[0..255] of Byte;
begin
  Move(a, t, n); Move(b, a, n); Move(t, b, n);
end;

function Sum32(const buf; count: LongInt): LongInt;
var k: LongInt;
begin
  Result := 0;
  for k := 0 to count - 1 do Result := Result + TLongArray(buf)[k];
end;
```

A typecast views the variable as it is: `LongInt(x)` reads a `LongInt`
variable, and a scalar type read over a byte array or a string's characters
takes their bytes, as a typecast pointer does. PSCAL keeps other values as
values, so viewing a `LongInt` as a `Single`, or a record as a different
record type, is a runtime error rather than a reinterpretation of its bits.
`Move` between variables of different kinds (a `LongInt` into a byte array, a
record into a buffer and back) copies their bytes as `SizeOf` lays them out.

A variable declared `absolute` shares another variable's storage, as in Free
Pascal, where that has a meaning for values:

* over a variable of the same type, it is another name for that variable
  (`j: LongInt absolute i`);
* over an untyped parameter, it is the caller's variable viewed as its type,
  like a typecast (`bytes: array[0..255] of Byte absolute buf` in
  `procedure P(var buf; n: Integer)`);
* over an ordinal of the same size, it is the same bits read as its own type
  (`chval: Byte absolute ch`, `si: SmallInt absolute w`). A `Byte` over a
  string is the string's length, `s[0]`, so `len := 3` shortens it and
  `Dec(len)` drops its last character.

`absolute` over a variable of another type (bytes over a `Double`, a set or a
record) is a compile error, since PSCAL keeps values as values and does not
read one as another's bytes; so is `absolute` at a memory address
(`absolute $40:$6C`). The target is a whole variable, not a field or
element.

`inline;` after a routine's header is a hint, as in Free Pascal. A routine of a
few plain statements that declares nothing is put in line where it is called,
if the names in it mean the same there; any other is called as without the
word. What the program does is the same.

A routine is declared once in its scope; there is no overloading. A second
procedure or function of the same name in the same scope is a compile error
naming both lines. A `forward` declaration followed by its body, and a unit's
interface declaration followed by its implementation, are one routine. A
routine nested inside another may reuse an outer routine's name.

Every call must name a declared routine, a built-in, or a procedure or
function variable; anything else is a compile error, including a call in a
branch that never runs (`if false then ...`).

### **User-Defined Types**

Types are defined in a `type` block. A routine's own `type` block declares
types for that routine and the routines nested in it: a local `TVal = Byte`
hides a global `TVal = Integer` there, and the global one is unchanged
everywhere else (before and after the routine). A local pointer type may name a
local type declared after it (`PPair = ^TPair; TPair = record ... end`), and
points to the local one when it hides an outer type of that name.

* **`record`:**
    ```pascal
    type
      MyRecord = record
        field1: integer;
        field2: string;
      end;
    ```

    `SizeOf` of a record is the size Free Pascal lays it out in on a 64-bit
    target: each field starts at a multiple of its alignment (its size up to 8
    for a number, 2 for a ShortString (so a record of `string[5]` and a `Byte` is 8 bytes), 8 for a long string, pointer or dynamic
    array, its element's for a fixed array, its widest field's for a record),
    the arms of a variant part overlay one another from one offset, and the
    size is rounded up to the record's widest alignment. A `packed record` has
    no padding; `{$packrecords N}` or `{$A N}` caps each alignment at N bytes,
    `{$A-}` packs every record, and `C`, `DEFAULT` or `NORMAL` restore the
    natural layout. An enumeration takes 4 bytes, or 1 in `{$mode delphi}`;
    `{$packenum N}` or `{$Z N}` sets it for the enumerations declared after
    it, also inside one `type` section (a type keeps the size in force where
    it was declared). As in Free Pascal, `{$Z 4}` with a blank is not read. `Move` and `FillChar` over a whole
    record take that size. `Integer` is 32 bits in PSCAL (16 in Free Pascal's
    default mode), so a record of `Integer` fields can be larger than there.
    A variable, field or element of a subrange type takes the subrange's size,
    the fewest of 1, 2, 4 and 8 bytes that hold it (`1..5` is 1, `-200..200`
    is 2).

    In a `bitpacked record` or `bitpacked array` a field or element of an
    ordinal type takes only its bits, from any bit, low bit first: a subrange
    the bits of its high bound (two's complement when it goes below zero, so
    `-4..3` is 3 bits), an enumeration those of its last ordinal, `Boolean`
    1, `Char` 8, an integer type its full width. Any other type (a real, a
    string, a set, a record, an array that is not bitpacked) takes its bytes
    from the next byte boundary, and so does a variant part. The whole value
    is a whole number of bytes with no further padding, and each row of a
    multi-dimensional bitpacked array starts on a byte. So `bitpacked record
    a: 0..7; b: Boolean; c: 0..31; end` is 2 bytes, a `bitpacked array[0..9]
    of 0..3` 3. `BitSizeOf` of such a field or element is its bits; of
    anything else it is 8 times `SizeOf`. Typed files, `BlockRead` and
    `BlockWrite`, and `FillChar` (which may fill part of the value) use the
    same bits, as Free Pascal's do. A `packed array` is laid out as an
    unpacked one, as in Free Pascal.

    A record cannot contain a field of its own type: that is the compile error
    `record 'TNode' cannot contain a field of its own type; use a pointer
    (^TNode)`. A method may take or return its own record type, and a method
    can be called on the record a call returns: `s.Add(2).Add(3).Total`,
    `Mk(5).Total`. A method called on a record variable (`r.Push(4)`) works on
    that variable, so a change made through `myself^` stays in `r`.

    As an extension, a record may embed one base record with `inherit`:
    ```pascal
    type
      TBase = record
        value: integer;
        procedure Bump;
      end;

      TChild = record
        inherit TBase;
        labelText: string;
      end;
    ```

    This follows PSCAL's Go-style composition direction rather than classic
    Pascal class inheritance. The embedded base occupies the leading portion of
    the derived record's storage, and the base record's fields and methods are
    promoted for member lookup on the derived record. Only a single embedded
    base is currently accepted, and it must resolve to a record type. The base
    may embed a base of its own: in a chain `TA` <- `TB` <- `TC`, `TA`'s
    fields and methods reach `TC`, and a `^TC` assigns to a `^TA`.

    As in Go, a method call is bound by the static type of its receiver: a
    call through a `^TBase` (including `myself` inside a `TBase` method) runs
    `TBase`'s method even when the record is a `TChild` that declares its own.
    Only a call through an interface picks the method by the record behind it.
    `virtual` is accepted on a method and changes nothing: a plain method
    behaves the same, through a pointer and through an interface. `override`
    and `abstract` are not accepted.

    Variant records are also accepted:
    ```pascal
    type
      Expr = record
        case kind: integer of
          0: (name: char);
          1: (left, right: ^Expr);
      end;
    ```

    Both tagged and untagged classic Pascal forms are accepted:
    ```pascal
    type
      Cell = record
        case Byte of
          0: (name: string);
          1: (value: integer);
      end;
    ```

    Variant arms overlay one another's bytes, as in Free Pascal: a field
    reads what the other arms last stored there, laid out as `SizeOf` lays
    them out (little-endian) and reinterpreted as its own type. With
    `case byte of 0: (l: longint); 1: (lo, hi: word)`, storing `l := 70000`
    makes `lo` 4464 and `hi` 1. This holds for integers of every width,
    Char, Boolean, enumerations, reals, Currency, sets, static arrays,
    short strings and records made of those. Arms of other types (pointers,
    long strings, dynamic arrays, classes) are not reinterpreted: such an
    arm shares its value with arms of its own kind, and using one whose kind
    differs from the one stored last (a pointer after a Boolean, say, as
    `New(R.P)` does) starts it from its type's zero value. A short string
    holding a NUL byte reads up to the NUL. Pointers to a variant field or
    to an element of one (a VAR parameter, `@r.f`, `@r.bytes[k]`) read and
    write the shared bytes too, in order with stores to the other arms. A
    variant part nested in an arm starts where that arm has got to, as
    `SizeOf` counts it.

    Delphi-style named record constructors are also accepted as an extension in
    expression context when the target record type is known from the assignment
    or formal parameter:
    ```pascal
    rule := (currentState: 1;
             readSymbol: 0;
             moveCmd: (direction: Right);
             newState: 2);
    ```

    This constructor syntax is not standard Pascal. PSCAL uses the surrounding
    type context to decide which record type the field names belong to.

    > **Note:** Traditional Turbo/Delphi `object`/`class` syntax is deliberately
    > omitted.  PSCAL Pascal achieves polymorphism with plain `record`s that may
    > declare methods, closures, and Go-style interface boxing (see
    > `examples/base/GoStyleClosureInterfaceDemo`).  Keywords such as `class`,
    > `object`, and `implements` are not recognised by the parser; use records +
    > interfaces instead.

* **`array`:**
    ```pascal
    type
      MyArray = array[1..10] of real;
      TIntArray = array of Integer;
    ```

    See "Dynamic arrays" and "Static arrays" below; enumerations, sets and
    pointers follow them.

#### Closures and Go-style composition

PSCAL Pascal’s “OO” story mirrors Go: you build concrete records with
methods, capture state via nested routines, and expose behaviour through
interfaces.  From the `examples/base/GoStyleClosureInterfaceDemo` example:

```pascal
type
  TClosureRunner = record
    labelText: string;
    nextValue: function: integer;  { closure producing the next tick }
    procedure Run; virtual;
  end;

procedure TClosureRunner.Run;
var
  runner: ^TClosureRunner;
  next: function: integer;
begin
  runner := myself;          { implicit when called via an interface }
  next := runner^.nextValue; { closure captured in factory }
  writeln(runner^.labelText, ' tick=', next());
end;

function MakeRunner(const name: string): IRunnable;
var
  current: integer;
  runner: ^TClosureRunner;

  function Next: integer;
  begin
    Inc(current, 2);
    Next := current;
  end;
begin
  New(runner);
  runner^.labelText := name;
  runner^.nextValue := @Next;     { closure escapes via record field }
  MakeRunner := IRunnable(runner); { boxed record behaves like Go interface }
end;
```

Nested closures (`Next`) capture lexical variables (`current`) even after the
factory returns.  When you cast a pointer to an interface (`IRunnable(runner)`),
the runtime boxes the record and its vtable, giving you Go-style method sets
without introducing new syntax.

Inside a method, a field can be used by its bare name (`Get := n * 2`,
`n := 5`, `c[i] := 0`, `Inc(count)`, `next^.v`) or through `myself`
(`myself^.n`, or `p := myself; p^.n`); a local variable or parameter of the
same name hides the field, and the field hides a variable, constant, type or
routine of that name outside, or a built-in routine (`Inc(floor)` for a field
`floor`). A routine declared inside the method, with a name or without, uses the
fields and methods in the same way. It works on the record the method was called
for, also when it is kept and called after the method has ended. A field and a method of
one record may not share a name, and two fields may not either: names do not
differ by case, so `ops` and `function Ops` is the compile error `Duplicate
identifier`, as in Free Pascal. So is a constant and a variable of one name in
the same declarations (`const N = 7;` with `var n`).
`with myself^ do` is not needed. Another method of the record, or the
method itself, is called by its bare name too (`Push(x)` is
`myself^.Push(x)`), as in Free Pascal; a call whose arguments do not fit the
method (`Assign(f, Name)` in a method of a record that has an `Assign(x)`)
calls the routine of that name. A method without parameters can be the
receiver of another call (`Twice.Eval(5)`, `Twice.k`), and so can one with
arguments (`not Intersect(o).IsEmpty`). `Self` is the receiver,
as in Free Pascal's advanced records: `Self.k`, `Self.Twice.Eval(1)`,
`Dump(Self)`, and `Grow(Self)` for a `var` parameter changes the receiver.
`myself` keeps the method's receiver
across a call to another record's method or an interface call, and can be
used in the arguments of such a call (`other^.Attach(myself)`). Outside a
method, a function method is called through the record (`r.Dbl`, `p^.Dbl`,
or through a call that returns a pointer to one, `bank.At(3)^.Deposit(5)`)
and, inside `with r do`, by its bare name (`Get`).

Every method an interface names must exist on the record; `virtual` is
allowed there but not required, and a plain method dispatches through the
interface the same way. A record missing one is a compile error (`Record 'ty'
is missing virtual method 'a' required by interface 'ia'`). An interface
method may be a function (`function Name: string;`), and a method promoted by
`inherit` counts. A pointer to a derived record assigns to a pointer to its
base record (`b := c`). Converting a record *value* to an interface
(`g := v`) boxes a copy: changing `v` afterwards does not change what `g`
calls.

`x as TRec` and `x is TRec` are both an assertion, not a test: `is` gives the
pointer, not a Boolean, and a mismatch ends the program (`Interface assertion
expected 'ty' but receiver is 'tx'`) even inside `try`. There is no way to ask
"is it a TRec?" without stopping. `as` takes the record's name, not its pointer
type (`i as PX` is refused). The result is a pointer, so a field is read
through `^`: `(i as TRec)^.n` (`(i as TRec).n` is refused), and
`with (i as TRec)^ do` works.

For a practical guide focused on closure escape, anonymous routine literals,
`myself`, proc/function pointers, and interface boxing, see
[`pascal_closures_for_dummies.md`](pascal_closures_for_dummies.md).

#### Dynamic arrays

Dynamic arrays are declared with an open bound (`array of <Type>`) and default to
length zero. Allocate or resize them with `SetLength`:

```pascal
type
  TIntArray = array of Integer;

var
  values: TIntArray;
begin
  SetLength(values, 3);  { grows from 0 to 3 elements }
  values[0] := 10;
  values[1] := 20;
  values[2] := 30;
  SetLength(values, 5);  { preserves the first three slots and zero-initialises the tail }
  SetLength(values, 2);  { shrinks in place and keeps the leading elements }
end;
```

`SetLength` accepts multiple dimensions (`SetLength(matrix, rows, cols)`) and
retains overlapping contents when you resize nested arrays. `values := nil`
empties a dynamic array as `SetLength(values, 0)` does, and a later
`SetLength` grows it again.
A `var` parameter, a `with` or a pointer that leads to an element goes on with
that element when `SetLength` changes the array's length, also when a longer
one has to move the elements (Free Pascal leaves such an address in the old
place). Only a pointer kept in a record, an array or on the heap is not moved
along: it goes on with the old elements then, which stay for it.
`alias := values` makes both names share the elements, so a write through one
is seen by the other. `SetLength` on either one gives it its own array (even
to the same length); the other keeps the old elements and length.
`Length(m[0])` and `m[i][j]` / `m[i, j]` both index a multi-dimensional
dynamic array; `SetLength(m, 3)` keeps the rows that exist.

The usual helpers work with dynamic arrays:

* `Length(arr)` reports the current element count.
* `Low(arr)` is `0` when the array has elements and remains `0` for empty arrays.
* `High(arr)` evaluates to `Length(arr) - 1` for populated arrays and `-1` when
  the array is empty.
* Array selectors may be applied directly to function-call results, for example
  `BuildValues(10)[1]`.

`Low` and `High` of an alias follow its own length, so after
`SetLength(alias, Length(alias) + 1)` they describe `alias`, which now has an
array of its own.

A dynamic array may start out with values, as a variable or a typed constant:
`var W: array of Integer = (1, 2);`, `const V: array of Integer = (5, 6, 7);`.
In a statement the values stand in brackets, or come from the type's own `Create`:

```pascal
values := [1, 2, 3];
values := values + [4];                { also Concat(values, [4]) }
values := TIntArray.Create(5, 6);
Insert(7, values, 1);                  { 5, 7, 6; an array goes in as its elements }
Delete(values, 0, 2);                  { 6 }
rest := Copy(values, 0, 1);
```

`Insert([x], m, 0)` into an array of arrays puts in one row, unless the elements in the brackets are
arrays themselves.

`Default(T)` is a type's empty value: `0`, `''`, `False`, `nil`, an array of no elements, or a record
of such.

#### Static arrays

A static array has fixed bounds of any ordinal type: `array[1..10] of Real`,
`array[-2..2] of Integer`, `array[TDay] of Integer`, `array['a'..'z'] of
Integer`. `Low` and `High` give its bounds in the index type (`High` of an
`array[TDay]` is a `TDay` and prints by name). `array[1..3, 1..3] of T` and
`array[1..3] of array[1..3] of T` are the same, and `m[i, j]` and `m[i][j]`
both index them. A typed constant gives the rows in nested parentheses
(`M: array[1..2, 1..2] of Integer = ((1, 2), (3, 4))`). `b := a` copies a
static array, and passing one by value or `const` passes a copy.

Global variables and every array, record and field in them start at zero
(`0`, `''`, `False`, `nil`), as do new elements from `SetLength`; a row added
by `SetLength(m, 3)` starts empty.

#### Enumerations, sets and pointers

* **Enumerated Types:**
    ```pascal
    type
      TColor = (cRed, cGreen, cBlue);
    ```

    An enumeration can also be written in place, without a type name, as Free
    Pascal allows: `var Size: (Small, Medium, Large);`, a record field
    `Kind: (kA, kB);`, or `set of (sA, sB, sC)`.

    `Write`, `WriteLn` and `Str` give a value's name spelled as its
    declaration spells it (`cGreen`), however the program spells it where
    it uses it. With a width, `WriteLn(c:10)`, the name is right-justified
    like any other field; Free Pascal left-justifies this one type. This
    holds for any enumerated value, so `High(TColor)`, `Low(TColor)`,
    `Succ(cRed)` and `Pred(cBlue)` print names too.

    With `uses TypInfo`, `GetEnumName(TypeInfo(T), N)` gives the name of
    ordinal N of an enumerated type T (`''` outside it) and
    `GetEnumValue(TypeInfo(T), S)` the ordinal of the value named S, the
    case ignored, or -1. `TypeInfo` takes an enumerated type here; PSCAL has
    no other run-time type information.
* **Sets:**
    ```pascal
    type
      TCharSet = set of char;
      TDays = set of TDay;
    var
      work, weekend: TDays;
    begin
      work := [Mon..Fri];            { a range in a constructor }
      weekend := [Sat, Sun];
      if (work * weekend = []) and (Mon in work) then ...
    ```

    The set operators are Free Pascal's: `+` union, `-` difference, `*`
    intersection, `=` and `<>`, `<=` (subset), `>=` (superset) and `in`
    (membership). Free Pascal's `><` (symmetric difference) is not accepted;
    write `(A - B) + (B - A)`. A constructor takes values and
    ranges (`['a'..'z', '_']`). `[]` is the empty set (`s := []`, `s = []`).
    `Include(S, X)` and `Exclude(S, X)` are `S += [X]` and `S -= [X]`, and
    `Include` works across a range such as `set of 0..300`. A set expression
    can be passed to a set parameter (`Show(Weekend + [Mon])`). `FillChar` with
    0 empties a set, or every set of an array of them. `Write` of a set is not
    Free Pascal's (fpc refuses it); print the members with `for ... in`.

    `SizeOf` of a set, or of a set type (`SizeOf(TDays)`), is Free Pascal's: 4
    bytes when no element is past 31, else 32. With `{$packset 1}` (packed
    sets) or in `{$mode delphi}` it is the bytes from the first element's to
    the last's, with 3 rounded up to 4. Free Pascal allows no element past
    255; PSCAL does, and such a set is a bitmap from element 0 to the last,
    rounded up to 4 bytes: `set of 10..2000` is 252, `set of 0..300` is 40.
* **Pointers:**
    ```pascal
    type
      PInteger = ^integer;
    ```

    Free Pascal's predefined pointer types (`PByte`, `PWord`, `PLongWord`,
    `PInteger`, `PInt64`, `PUInt64`, `PQWord`, `PSingle`, `PDouble`, `PChar`
    and the rest) need no declaration. A pointer to a fixed-size type can be
    read and written over a string's characters or a byte array, as in Free
    Pascal: `PUInt64(@S[I])^ := V` writes 8 bytes, little-endian, and
    `W := @Bytes[K]` for a `W: ^Word` (or passing `@Bytes[K]` to a `PWord`
    parameter) reads Words there. Stepping such a pointer (`Inc`, `P + 1`,
    `P[I]`) moves by its type's size. PSCAL keeps other variables as values, not
    raw bytes, so a cast that reinterprets one (`PByte(@AnInt64)^`) is a runtime
    error, as are a read or write past the end of the string or array and a
    write that would put a #0 byte in a string. `FillChar(S[I], N, C)` sets N
    of a string's characters (`C` may not be `#0`).

### **Units and Modules**

The language supports modular programming through **units**. A unit is a separate source file that encapsulates constants, types, variables, procedures, and functions.

* **`unit`:** The first keyword in a unit file.
* **`interface`:** The public part of the unit, where declarations are made available to other programs or units.
* **`implementation`:** The private part of the unit, where the code for the interface's procedures and functions is written.
* **`uses`:** A clause to import other units.
* **`initialization`:** Statements at the unit's end that run before the program does, the units it uses
  first. A plain `begin` does the same.
* **`finalization`:** Statements behind them that run after the program, the last unit's first: after its
  end, `Halt`, a run-time error or an exception that nothing takes, but not after Ctrl-C. The program's
  exit status stays, unless a section ends in some other way than at its end.

A unit named in `uses` that has no file is skipped rather than refused, since
most of what a Free Pascal program takes from `SysUtils`, `StrUtils` or `Math`
is built in. Those names, and the other well-known ones, are skipped silently;
any other name gets a warning. A program's own routine takes a name a unit
also has (the unit's stays reachable as `Unit.Name`, a function with no
arguments included: `mylib.GetPi`).

Names available with no declaration and no `uses` clause: `Pi`, `MaxInt` and
`MaxLongint` (2147483647), `LineEnding` and `sLineBreak` (the line break
`Writeln` writes, a single LF on every host PSCAL runs on, as in Free Pascal on
Linux and macOS), `ErrOutput` (standard error, as `StdErr`), and
`ExitCode`, the program's status when its main block ends or `Halt` is called
with no status. Also System's `DirectorySeparator` (`/`), `PathSeparator`
(`:`), `AllFilesMask` (`*`), `ChDir(Dir)` (a failure is an I/O error, 3
for a directory that is not there; `ChDir('')` does nothing), `GetDir(Drive, S)` (the current
directory; there are no drives), `Addr(X)` (as `@X`), `BitSizeOf(X)`, and
the type names `Comp` (an Int64, as Free Pascal has it on these machines),
`ValReal`, `CodePointer`, `UnicodeChar`, `THandle` and `TDateTime`. The SysUtils conversions listed below, `SameText`, `IsNaN`,
`IsInfinite`, `IsZero`, `SameValue`, `BoolToStr`, `StrToBool`, `IntToHex`, `GetTempDir` and `DeleteFile` also need no `uses` line: the unit is loaded when a program names
one of them. `IsZero(A, Epsilon)` and `SameValue(A, B, Epsilon)` come from Free Pascal's Math unit;
an `Epsilon` of 0 (the default) means Free Pascal's tolerance for Double, 1E-12.

`Copy(A)` is a copy of all of a dynamic array, and `Copy(A, Index)` or `Copy(S, Index)` everything
from `Index` on, as in Free Pascal.
`Copy(A, Index, Count)` on a one-dimensional array returns a new dynamic array of `Count` elements
starting `Index` elements in (counting from 0), each element copied as an assignment copies it.
As in Free Pascal, `Index` and `Count` are clamped to the array, so a slice past the end is shorter
or empty rather than an error.
A static array of Char is the exception: as in Free Pascal it stands for the text it holds (up to
its first `#0` when it starts at index 0), and `Copy` gives a string, counting `Index` from 1.

`uses Classes` gives Free Pascal's `TStringList` (and `TStrings`, the same
type), although PSCAL has no classes. The unit (`lib/pascal/classes.pl`)
defines it as a pointer to a record with methods, and the front end turns the
class syntax a program uses into calls on that record: `TStringList.Create`,
`Free`, `FreeAndNil`, `L[i]`, `for S in L`, the methods (`Add`, `Append`,
`AddPair`, `AddStrings`, `AddText`, `Assign`, `Clear`, `Delete`, `Insert`,
`Exchange`, `Move`, `IndexOf`, `IndexOfName`, `Find`, `Equals`, `Sort`,
`LoadFromFile`, `SaveToFile`, `BeginUpdate`, `EndUpdate`) and the properties
(`Count`, `Capacity`, `Text`, `CommaText`, `DelimitedText`, `Delimiter`,
`QuoteChar`, `StrictDelimiter`, `NameValueSeparator`, `Sorted`, `Duplicates`,
`CaseSensitive`, `Strings[]`, `Names[]`, `Values[]`, `ValueFromIndex[]`). They
behave as Free Pascal 3.2.2's do, errors included (`EStringListError`,
`EFOpenError`, `EFCreateError`, with the same messages). Two differences:
`Sort` is a stable merge sort, so strings that compare equal (`apple` and
`Apple` in a list that is not case sensitive) keep their order, where Free
Pascal's quicksort, with its random pivot, may swap them; and objects
(`Objects[]`, `AddObject`), owned objects and custom sort functions are
refused with a compile error.

A unit that several units and the program all use is loaded once.

Library units that come with PSCAL (`lib/pascal`) and follow Free Pascal's:

- **SysUtils**, which also loads by itself on first use, adds to the conversions
  below: `CurrToStr`, `StrToCurr`, `StrToCurrDef`; dates and times as a
  `TDateTime` (a `Double` of days): `Now`, `Date`, `Time`, `EncodeDate`,
  `DecodeDate`, `EncodeTime`, `DecodeTime`, `DayOfWeek`, `DateToStr`,
  `TimeToStr`, `DateTimeToStr`, `FormatDateTime` and `GetLocalTime` (a
  `TSystemTime` record), to the millisecond; `FloatToStrF(X, Format, Precision, Digits)` with
  `TFloatFormat` (`ffGeneral`, `ffExponent`, `ffFixed`, `ffNumber`,
  `ffCurrency`, the currency sign `$` after the amount, as Free Pascal's default
  settings have it).
  `FileExists(Name)` is False for a directory, as in Free Pascal, and
  `DirectoryExists(Dir)` is True for a directory; both work without
  `uses SysUtils`. `GetCurrentDir` gives the current directory as a string.
  `DefaultFormatSettings` are Free Pascal's: `ShortDateFormat` `d/m/y`,
  `LongDateFormat` `dd" "mmmm" "yyyy`, `ShortTimeFormat` `hh:nn`,
  `DateSeparator` `-`, `TimeSeparator` `:`, `DecimalSeparator` `.`,
  `ThousandSeparator` `,` (so `DateToStr` of 2024-03-09 is `9-3-24`, and
  `TimeToStr` gives `07:05:09`). `DayOfWeek` is 1 for Sunday (2024-03-09
  gives 7). `FloatToStr(x, fs)`, `Format(f, args, fs)` and
  `FormatFloat(pattern, x, fs)` take the `TFormatSettings` record itself
  (`fs := DefaultFormatSettings; fs.DecimalSeparator := ','`); with it,
  `FloatToStr(1.25)` is `1,25`, and `FormatFloat('#,##0.00', 1234567.891)` is
  `1.234.567,89` when the thousand separator is `.`. A `.` or `,` in a
  pattern follows the settings.
  `FindFirst(Dir)` gives the first name in a directory and `FindNext` the next
  one, `''` at the end. With a search record they are Free Pascal's:
  `FindFirst(Path, Attr, Info)` with a pattern as `'*.pas'`, `FindNext(Info)` and
  `FindClose(Info)`, where `Info` is a `TSearchRec` (`Name`, `Size`, `Attr`, `Time`) and
  the result 0, or -1 when there is nothing more.
  `TStringArray` is SysUtils' name for `array of string`, the type `S.Split`
  returns; it needs `uses SysUtils`. The result of `Split` also assigns to a
  variable declared `array of string` or of a program's own
  `type TA = array of string`.
  `QuotedStr(S)` puts `S` in single quotes and doubles each quote inside it
  (`QuotedStr('it''s')` is `'it''''s'`, which prints as `'it''s'`), and
  `AnsiQuotedStr(S, QuoteChar)` does the same with another quote character.
  File names: `ExtractFileName`, `ExtractFileExt`, `ExtractFileDir`,
  `ExtractFileDrive`, `ChangeFileExt`, `LastDelimiter`, `IsDelimiter`, the
  constants `PathDelim`, `DriveDelim`, `PathSep`, `ExtensionSeparator`,
  `MaxPathLen` and the `fa*` and `fm*` constants; directories:
  `CreateDir`, `RemoveDir`, `RenameFile`, `ForceDirectories`. More dates:
  `IsLeapYear`, `IncMonth`, `TTimeStamp` with `DateTimeToTimeStamp`,
  `TimeStampToDateTime` and `TimeStampToMSecs`, `TryEncodeDate`,
  `TryEncodeTime`, `ComposeDateTime`, `MonthDays`, the `HoursPerDay` ...
  `MSecsPerDay` constants, `DateDelta` and `UnixDateDelta`, and the parsers
  `StrToDate`, `StrToTime`, `StrToDateTime` with their `TryStrTo...` and
  `StrTo...Def` forms, which read as Free Pascal's do (the order the short
  date format gives, a two-digit year in the century window) and raise
  `EConvertError` with its messages. `FormatSettings` is `DefaultFormatSettings`
  under a second name, as in Free Pascal; its fields can also be named alone
  (`DecimalSeparator := ','`, `ShortDateFormat`), as Free Pascal's
  deprecated globals, and mean the same field. `TBytes` and `TSysCharSet`
  are SysUtils' types.
- **DateUtils** (`lib/pascal/dateutils.pl`): the parts of a `TDateTime`
  (`YearOf` ... `MilliSecondOf`, `DayOfTheYear`, `DayOfTheWeek` with Monday
  as 1, `WeekOf` and `WeekOfTheYear` as ISO weeks, `MinuteOfTheDay`,
  `SecondOfTheDay`, `MilliSecondOfTheDay`), checks (`IsValidDate`,
  `IsValidTime`, `IsValidDateTime`, `IsInLeapYear`, `IsPM`), counts
  (`DaysInAMonth`, `DaysInMonth`, `DaysInAYear`, `WeeksInAYear`), `Today`,
  `Yesterday`, `Tomorrow`, the starts and ends of years, months, weeks and
  days, the `...Between` and `...Span` counts, `WithinPast...`, `IncYear`
  ... `IncMilliSecond`, `EncodeDateTime`, `DecodeDateTime`, `EncodeDateWeek`,
  `EncodeDateDay`, the `Recode...` routines with `RecodeLeaveFieldAsIs`,
  `CompareDateTime`, `SameDate` and their kin, `DateTimeToUnix` and
  `UnixToDateTime`, and the constants (`OneHour`, `OneSecond`, `DayMonday`
  ..., `MonthJanuary` ..., `ApproxDaysPerYear`). They give what Free Pascal
  3.2.2's give, exceptions and their messages included. PSCAL has no
  routine overloading, so only one form of each is there (no `AExact`
  argument on the `...Between` counts).
- **Types** (`lib/pascal/types.pl`): `TPoint`, `TRect` (with both of its
  views, `Left`/`Top`/`Right`/`Bottom` and `TopLeft`/`BottomRight`), `TSize`,
  `TSmallPoint`, `TPointF`, `TDuplicates`, and `Point`, `Rect`, `Bounds`,
  `Size`, `PtInRect`, `IsRectEmpty`, `EqualRect`, `IntersectRect`,
  `UnionRect`, `OffsetRect`, `InflateRect`, `CenterPoint`. The records'
  methods are not there, as PSCAL has no classes.
- **Strings**: the PChar routines are built in (`StrLen`, `StrCopy`,
  `StrCat`, `StrComp`, `StrPos`, `StrNew` ...); the unit adds `StrMove`,
  `StrECopy`, `StrLCat` and `StrRScan`. A typed constant `P: PChar = 'text'`
  points at its text, as in Free Pascal. `PtrUInt(P)` (and `Longint(P)`) of a
  PChar into an array of Char counts one per character, so the difference
  of two such addresses is a count of characters.
- **Dos**: `FSplit`, `FExpand` (`~`, `.` and `..` resolved), `FSearch`, `GetFAttr(F, Attr)` (a file
  variable with a name assigned; Directory, ReadOnly and Hidden, as Free
  Pascal gives them on Unix), the
  `PathStr`, `DirStr`, `NameStr`, `ExtStr` and `ComStr` types, the file
  attribute constants (`ReadOnly` ... `AnyFile`) and `SwapVectors` (which
  does nothing, as on Unix).

`WriteStr(S, Args...)` puts into the string variable `S` what
`Write(Args...)` would print, `:W` and `:W:D` included.

Floats are formatted as Free Pascal formats them, digit for digit: `Write`,
`WriteStr` and `Str` (`X:W:D` and `X:W`), `FloatToStr`, `FloatToStrF`,
`FormatFloat(Pattern, X)` (the `0`, `#`, `.`, `,`, `E+`/`E-`, quoted text and
`;` sections of a pattern) and `Format`'s `%e`, `%f`, `%g`, `%n` and `%m`.
An infinity or a NaN is `+Inf`, `-Inf` or `Nan`, right-justified in the
width, with `:W:D` too.
`Format` also takes `%n:` argument indexes and `*` for a width or precision,
and writes `%x` in capitals. `FormatFloat(X, Decimals)`, with the number first,
is PSCAL's own form (`X` with that many decimals). `string(X)` (and
`AnsiString(X)`) turns a Char, a string or a PChar into a string; anything
else is refused, as Free Pascal refuses it.
- **Math**: `ArcTan2`, `Hypot`, `Ceil64`, `Floor64`, `Cot`/`Cotan`, `Sec`,
  `Csc`, `DegToRad`, `RadToDeg`, `GradToRad`, `RadToGrad`, `CycleToRad`,
  `RadToCycle`, `IntPower`, `Ldexp`, `Log2`, `LogN`, `Sign`, `EnsureRange`,
  `InRange` (`EnsureRange` and `InRange` take Int64, and a call with a real
  argument uses their Double forms, as Free Pascal's overloads do), `CompareValue`
  (-1, 0 or 1, the `TValueRelationship` constants `LessThanValue`,
  `EqualsValue` and `GreaterThanValue`; integers, or reals with an optional
  `Delta` within which two values are equal), `RandomRange`, `DivMod`
  (`DivMod(Dividend, Divisor, Q, R)` with LongInt variables; the quotient
  truncates toward zero and the remainder has the dividend's sign, as `div`
  and `mod`), `MinValue`, `MaxValue`, `MinIntValue`,
  `MaxIntValue`, `Sum`, `SumInt`, `SumOfSquares`, `Mean`, `Variance`, `StdDev`,
  `PopnVariance`, `PopnStdDev`, `SquaredDeviations`, and `GetPrecisionMode` /
  `SetPrecisionMode` (accepted; arithmetic stays Double). `Variance` and
  `StdDev` divide by n-1 (2, 4, 6, 8 give 6.67 and 2.58), `PopnVariance` and
  `PopnStdDev` by n; they, `Sum` and `Mean` take a static or dynamic array of
  Double or an array literal, `SumInt` an array of Int64. `Floor` and `Ceil`
  give integers; `Max` and `Min` keep the argument type (`Max(3, 7)` is 7,
  `Min(2.5, 1.5)` is 1.5). `Power(x, y)` always gives a Real (`Power(2, 10)` is
  1024.0), as Free Pascal's does. Also `Float` (a Double), `SinCos`,
  `ArcSinh`, `ArcCosh`, `ArcTanh`, `MaxFloat`, `MinFloat`, and `NaN`,
  `Infinity` and `NegInfinity`. A real literal divided by a literal zero is
  the IEEE value (`1.0/0.0` is +Inf), as Free Pascal folds it; a division
  by zero at run time raises `EZeroDivide`.
- **`array of const`** parameters, as in Free Pascal: each element is a
  `TVarRec` (from SysUtils, loaded on its own) whose `VType` is one of the
  `vt*` constants (`vtInteger`, `vtBoolean`, `vtChar`, `vtExtended`,
  `vtString`, `vtPointer`, `vtPChar`, `vtAnsiString`, `vtCurrency`,
  `vtInt64`, `vtQWord`), with the value in the matching field (`VInteger`,
  `VExtended^`, `VAnsiString`, `VString^`, `VInt64^` ...). A call's `[...]`
  gives each element Free Pascal's kind; `Format(Fmt, Args)` takes such a
  parameter on. Unlike Free Pascal's variant record, each kind has a field
  of its own. An integer literal beyond Longint is a `vtInt64` (Free Pascal
  cuts it to a `vtInteger`).
- **Round** of a real takes a half to the even neighbour, as Free Pascal
  does: `Round(2.5)` is 2, `Round(-0.5)` is 0 (a Currency still rounds a
  half away from zero, as there).
- **SizeOf a subrange** type or field is the fewest of 1, 2, 4 and 8 bytes
  that hold its range, as in Free Pascal (`0..7` is 1, `0..70000` is 4).
  So is `SizeOf` of an untyped integer constant: it has the first of
  `ShortInt`, `Byte`, `SmallInt`, `Word`, `LongInt`, `Cardinal` and `Int64`
  that holds it (`const A = 8008`: `SizeOf(A)` is 2). A typed constant has its
  type's size (`T: Byte = 7` is 1).
- **BoolToStr(B, TrueS, FalseS)**, Free Pascal's three-argument form, gives
  `TrueS` or `FalseS`; `BoolToStr(B)` and `BoolToStr(B, True)` stay as before.
- **Low and High of a string**: a `string[N]` or `ShortString` runs from 0
  to N (255 for a ShortString), a long string from 1 to its length. Of a
  subrange type, they are its bounds, named constants included (`1..N`).
- A program's own variable or parameter named `Input` or `Output` hides
  the standard file of that name.
- **IfThen(Cond, A, B)**, StrUtils' and Math's, is built in as one routine
  for all their forms: the result is a string when either value is text, a
  Double when either is real, an Int64 when either is 64-bit, an Integer
  otherwise, and `B` defaults to `''` or 0. Both values are evaluated, as
  for any function.
- **StrUtils**: `Numb2USA(S)` puts a comma between each group of three digits
  counted from the right (`'1234567'` gives `'1,234,567'`); `ReverseString`,
  `DupeString`, `LeftStr`, `RightStr`, `MidStr`, `PadLeft`, `PadRight`,
  `PadCenter`, `AddChar`, `AddCharR`, `StartsStr`, `EndsStr`, `StartsText`,
  `EndsText`, `ContainsStr`, `ContainsText`, `PosEx`, `RPos`, `RPosEx`, `NPos`,
  `StuffString`, `Copy2Symb`, `Copy2SymbDel`, `Copy2Space`, `Copy2SpaceDel`,
  `DelSpace`, `DelSpace1`, `DelChars`, `Tab2Space`, `ReplaceStr`, `ReplaceText`,
  `IndexStr`, `IndexText`, `MatchStr`, `MatchText`, `WordCount`,
  `WordPosition`, `ExtractWord` (with `StdWordDelims` and `TSysCharSet`),
  `IsEmptyStr`, `TrimSet`, `TrimLeftSet`, `TrimRightSet`, `Hex2Dec`,
  `Dec2Numb`, `Numb2Dec`, `IntToBin`, `IntToRoman`, `RomanToInt`, and the
  `Ansi` forms of the start, end, contains, replace, index and match routines.
- **md5**: Free Pascal's RFC 1321 unit: `MD5String`, `MD5File`, `MD5Print`,
  `MD5Match`, the `MDString`/`MDFile`/`MDPrint`/`MDMatch` forms with a
  `TMDVersion`, and the `TMDDigest` type. `MD5Print` gives lower-case hex
  (`900150983cd24fb0d6963f7d28e17f72` for `abc`). `TMDVersion` is
  `MD_VERSION_2`, `MD_VERSION_4` or `MD_VERSION_5`; only `MD_VERSION_5`
  hashes, the others stop with a run-time error.
- **Base64**: `EncodeStringBase64` gives RFC 4648 with `=` padding (`'hi'` is
  `aGk=`, `'a'` is `YQ==`, `''` is `''`) and takes any bytes.
- **Dos**: `GetEnv(Name)`, `MkDir(Dir)`, `RmDir(Dir)`,
  `GetDate(Year, Month, Day, DayOfWeek)` and
  `GetTime(Hour, Minute, Second, Sec100)` (`Word` variables) work.
  `findFirst(Dir)` and `findNext` are the same routines as SysUtils'
  `FindFirst` and `FindNext` above: functions that give one name at a time,
  `''` at the end, in the order the directory holds them (not sorted), with
  subdirectories and without `.` and `..`. `GetFAttr(Path)` is 16 for a
  directory and 0 otherwise, also for a path that does not exist (test it with
  `FileExists`). `FindFirst(Path, Attr, Info)`, `FindNext(Info)` and
  `FindClose(Info)` with a `SearchRec` are Free Pascal's: procedures that set
  `DosError` to 0, or to 18 when there is nothing more.
- **mylib** (an example unit): `GlobalCounter` starts at 0, and `mylib.Add`
  reaches the unit's `Add` when the program has its own. `Greet(Name)` prints
  `Hello, <Name>!`.
- **Strings**: present so `uses Strings` compiles; its routines are the built-in
  PChar routines above.

A field can be read straight off a function's record result, as in `CurrentToken(State).Kind` or
`MakePair(1, 2).Left.Name`; the function runs once for each such read.

### **Limits**

A program that goes beyond one of these gets an error that says so.

| What | At most |
| :--- | :--- |
| Expressions, statements, types and routines inside one another | as deep as the compiler's stack allows, some thousand levels, and never more than 12,000 (`the program is nested too deeply`) |
| Routines declared inside one another | 255 |
| Records inside one another | 256 |
| Include files inside one another | 16. A file that cannot be opened is an error too |
| Units that use one another in a chain | 200. An error in a unit ends the compile, and the program does not run |
| Elements of one array | 16,777,216, or 268,435,456 when they are of type `Byte` |
| Elements of arrays inside one another, or in records | 134,217,728 in all |

### **Built-in Functions and Procedures**

The Pascal front end exposes the PSCAL VM's built-ins, including:

- File I/O: `Assign`, `Reset`, `Rewrite`, `Read`, `ReadLn`, `Write`, `WriteLn`, `Close`, `EOF`, `IOResult`, etc. `Eoln([F])` is true at a line end or the end of the file; `SeekEof([F])` and `SeekEoln([F])` first skip blanks and tabs (`SeekEof` line ends too). `Input` is a real text file: `Assign(Input, Name); Reset(Input)` redirects `Read`, `ReadLn`, `Eof` and `Eoln`. `SetTextBuf(F, Buf)` is accepted and does nothing. SysUtils' `FileRead(Handle, Buf, Count)` reads up to `Count` bytes from a host file descriptor (0 is standard input) into an array of bytes or chars and returns how many it read, or -1. `Append(f)` opens a text file for adding at the end; `Rename(f, NewName)` and `Erase(f)` work on an assigned file, and after `Rename` the file variable names `NewName`, as in Free Pascal; `Truncate` does not exist. A failed `Reset` or `Rewrite` ends the program unless `{$I-}` is written (see I/O checks); under `{$I-}` test `IOResult`, which is 0 after success and the error code after a failure (2 for a missing file, also for `Rewrite` in a missing directory and `Rename` of a missing file); reading it clears it. `Read(f, c)` of a `Char` at a line end gives the line feed (`#10`); `Read(f, s)` of a string reads to the end of the line and leaves the line break, blanks included (`Read(f, a, b); ReadLn(f, s)` on `10 20 alpha` gives `' alpha'`), and `ReadLn` of a string or a `Char` does not skip blanks either; so a second `Read(f, s)` gives `''` until `ReadLn` moves past it. Reading a text file past its end is not an error (`IOResult` stays 0), as in Free Pascal: the variable gets `''`, 0, `False` or, for a `Char`, Ctrl-Z (`#26`); a typed file read past its end sets `IOResult` to 100. `Write(g, 1+2)` on a typed file takes any expression.
- Untyped files: a plain `File` is opened with a record size, `Reset(F, RecSize)` or `Rewrite(F, RecSize)` (128 bytes when left off, as in Free Pascal). `BlockWrite(F, Buf, Count [, Done])` and `BlockRead(F, Buf, Count [, Done])` move `Count` records of that size between the file and `Buf`, which may be an array of any element type, one element (`W[2]`) or what a pointer leads to (`P^`), each with the elements behind it, a scalar or a record, laid out as `SizeOf` lays it out; `Done` gets the number of whole records moved, fewer than `Count` at the end of the file (0 past it). A transfer stops at the end of `Buf`: it never reads or writes past a string or array. `FileSize`, `FilePos` and `Seek` count records of `RecSize`. `Rewrite(F, 1)` / `Reset(F, 1)` give a byte file.
- String operations: `Length`, `Copy`, `Pos`, `StringOfChar`, `Concat`, `UpCase`, conversions (`IntToStr`, `RealToStr`).
  - `Delete(S, Index, Count)` removes `Count` characters from position `Index` (counting from 1), as in Free Pascal: `Delete(s, 6, 6)` on `'Hello world'` leaves `Hello`.
  - `Val(S, V, Code)` sets `Code` to 0, or to the 1-based position of the first bad character (`Val('12x', i, c)` gives `i = 0`, `c = 3`); `V` may be an integer, a real or an enumeration (the member's name, any case, after leading blanks; as in Free Pascal, a name that matches no member leaves the first member and a `Code` past the longest match). `Str(X, S)` and `Str(X:W, S)` work for integers and reals (`Str(7:4, s)` is `'   7'`).
  - `Copy(S, i, n)` is clamped like the array form: `Copy('abc', 2, 50)` is `bc` and `Copy('abc', 9, 2)` is `''`. Assigning a longer string to a `string[N]` cuts it to N characters. So does passing it for a `string[N]` or `ShortString` value or `const` parameter (a plain `string` parameter declared under `{$H-}` included): the routine gets the text cut to the parameter's length, as in Free Pascal.
  - The `Insert(sub, s, i)` statement counts from 1 (`Insert('XY', s, 2)` on `'abc'` gives `aXYbc`); the helper `s.Insert(i, sub)` counts from 0. `PadLeft(s, n)`, `PadRight` and `PadCenter` and the helper `.PadLeft(n)` pad with blanks; `.PadLeft(n, '*')` takes the fill character.
  - `S.Split([',', ';'])` takes one separator or an array of them, characters or strings (`S.Split(', ')`, `S.Split([', ', ';'])`), optionally followed by the options (`S.Split([',', ';'], TStringSplitOptions.ExcludeEmpty)`), and gives a `TStringArray` (see SysUtils); empty fields are kept unless `ExcludeEmpty` is given. `S.Trim(['x'])` strips those characters.
  - `Format` takes Free Pascal's `%d`, `%u`, `%s`, `%x`, `%e`, `%f`, `%g`, `%n`, `%m` and `%%`, with a width, a precision and the `-` flag: `Format('[%-6s][%5d][%.3d][%.4x]', ['ab', 42, 7, 255])` is `[ab    ][   42][007][00FF]`. A `Char` argument works for `%s`. Argument indexes count from 0 (`Format('%1:s-%0:s', ['a', 'b'])` is `b-a`). `IndexStr(s, [...])` gives the 0-based index, -1 when absent.
  - `IntToHex(-1, 4)` is `FFFFFFFF` (Longint width; the digit count is a minimum; an `Int64` variable or cast holding -1 gives `FFFFFFFFFFFFFFFF`, Free Pascal's Int64 overload) and `IntToHex(10, 6)` is `00000A`; `HexStr` and `BinStr` pad with zeros to the digit count; hex digits are capitals, and `5.ToHexString(4)` is `0005`.
- Ordinals: `Ord`, `Chr`, `Succ`, `Pred`, `Low`, `High`, `Inc`, `Dec`. `Succ` and `Pred` give the next and the previous value of an integer, `Char`, `Boolean` or enumerated value, of the same type; stepping past the type's last or first value is a run-time error (`ERangeError` for an enumeration, which a `try` catches). `Low` and `High` of a variable, field or element give the bounds of its type: for `d: 0..9` they are 0 and 9, for a variable of an enumeration or an enumeration subrange its first and last values. They always take an argument, so a program may still name its own variables or fields `pred` and `succ`.
- From SysUtils, with or without `uses SysUtils`: `StrToInt`, `StrToInt64`, `StrToFloat` (they raise `EConvertError` on text that is not a number, for a `try`..`except` to catch), `StrToIntDef`, `StrToInt64Def`, `StrToFloatDef` (a fallback value instead), `TryStrToInt`, `TryStrToInt64`, `TryStrToFloat` (a `Boolean` result and a `var` parameter, set to 0 when the text is not a number), `FloatToStr`, and `UpperCase`, `LowerCase`, `Trim` (it removes every character up to a blank, tabs and line ends included, as Free Pascal does; so do `TrimLeft` and `TrimRight`). Blanks before a number are allowed, blanks after it are not (`'12 '` is not a number, as in Free Pascal), and a leading `$`, `0x` or `x` (either case) marks hexadecimal, as in Free Pascal (`'$FF'` is 255, `StrToInt('x9')` is 9). The `EConvertError` messages are Free Pascal's: `"x" is an invalid integer` (also for a number out of the type's range, such as `StrToInt('99999999999')`) and `"zz" is an invalid float`.
- Free Pascal's type helpers from SysUtils, called as methods on a value: on strings `Length`, `ToUpper`, `ToLower`, `Trim`/`TrimLeft`/`TrimRight` (with optional characters), `PadLeft`/`PadRight`, `Contains`, `StartsWith`, `EndsWith`, `IndexOf`, `LastIndexOf`, `IndexOfAny`, `LastIndexOfAny`, `Substring`, `Insert`, `Remove`, `Replace`, `Split` (with `TStringSplitOptions.None` or `.ExcludeEmpty` as a second argument), `IsEmpty`, `CountChar`, `QuotedString`, `DeQuotedString`, `Equals`, `CompareTo`, `ToInteger`, `ToInt64`, `ToDouble`, `ToBoolean`, `ToCharArray`, `LastDelimiter` and `Chars[i]`; on integers `ToString`, `ToHexString`, `ToBoolean`, `ToDouble`, `MaxValue`, `MinValue`, `Size`; on reals `ToString`, `IsNan`, `IsInfinity`, `IsPositiveInfinity`, `IsNegativeInfinity`; on Booleans `ToString` and `ToInteger`; and on type names `string.Join`, `string.IsNullOrEmpty`, `string.Compare`, `Integer.Parse`, `Integer.TryParse`, `Double.Parse`, `Double.TryParse`, `Byte.MaxValue` and the like. A variable named like a type (a parameter `Word`) is the variable. Indexes count from 0, as in Free Pascal, `LastDelimiter` included, and `IndexOf`, `LastIndexOf`, `IndexOfAny` and `LastDelimiter` give -1 when nothing matches. `True.ToInteger` is 1. A receiver can be a call or a literal: `IntToStr(n).PadLeft(6)`, `'abc'.ToUpper`, `12.ToString`. A one-character literal is a `Char`, and a `Char` (literal or variable) takes no helper, as in Free Pascal: `'x'.ToUpper` is refused; write `UpCase('x')` or use a longer string. Free Pascal 3.2.2's own results are kept, among them `Boolean.ToString` giving `'-1'` and `'0'`, and `Insert` changing its receiver when that is a variable.
- `DefaultFormatSettings` (a `TFormatSettings` record from SysUtils): `Format`, `FormatFloat`, `FloatToStr`, `FloatToStrF`, `CurrToStr`, `StrToFloat` and the date and time routines (`FormatDateTime`, `DateToStr`, `TimeToStr`, `DateTimeToStr`) use its decimal and thousand separators, currency string, format and decimals, date and time separators, formats and month and day names. Each of those routines also takes a `TFormatSettings` as its last argument, as in Free Pascal.
- Math: `Sin`, `Cos`, `Tan`, `Sqrt`, `Ln`, `Exp`, `Abs`, `Odd`, `Round`, `Trunc`, `Frac`, `Random`.
- `RandSeed` (a Cardinal): a program that names it gets Free Pascal 3.2.2's random numbers. Its `Random`, `Random(N)` and `Randomize` then run fpc's Mersenne Twister, so a seed gives the numbers fpc gives: assigning `RandSeed` restarts the sequence at the next `Random`, `RandSeed` reads back as `not` the seed once a draw has used it (as in fpc, so setting the same seed again restarts it), `Random(N)` with an Int64 or QWord `N` is fpc's 64-bit form, and `Randomize` sets `RandSeed` from the clock. `Inc` and `Dec` work on it; it cannot be passed to a `var` parameter. A program that never names `RandSeed` keeps PSCAL's own generator, and units keep it too. A program that declares its own `RandSeed`, `Random` or `Randomize` keeps its own.
- Free Pascal's System routines: `Include(S, X)` and `Exclude(S, X)` (the same as `S += [X]` and `S -= [X]`), `Concat(S1, S2, ...)` of strings and characters, `Lo(X)` and `Hi(X)` (the low and high half of `X` by its own size: nibbles of a `Byte`, bytes of a `Word`, words of a 32-bit integer, 32-bit halves of a 64-bit one), `HexStr(Value, Digits)` and `BinStr(Value, Digits)`, `RunError(Code)` (ends the program with status `Code`), and `Assert(Condition [, Message])`, which ends the program with status 227 and the message on standard error when the condition is false and assertions are on (see Comments). `IntToHex(Value, Digits)` comes with SysUtils, loaded on its first use.
- Typed files: `file of T`, where `T` is a scalar, a record, a string (`string[N]` or `ShortString`, each element a length byte and `N` bytes, as Free Pascal stores it) or a static array, is binary and open for reading and writing after `Reset` or `Rewrite`, as Free Pascal's default `FileMode` opens it. `Seek(F, N)` moves to element `N` (counting from 0), `FilePos(F)` is the current element and `FileSize(F)` the number of elements. A record is stored field by field: a string field as Free Pascal stores a `ShortString` (a length byte, then the `N` bytes of `string[N]`, or 255 for `string`), an enumeration in 4 bytes and a nested record by its own fields. A pointer field takes Free Pascal's 8 bytes: a nil pointer is written as zeros and reads back as nil; writing one that is not nil is a run-time error, since an address means nothing in a file. SysUtils adds `GetTempDir` (`$TMPDIR`, or `/tmp/`, with a trailing delimiter) and `DeleteFile(Name)`, which is False when the file does not exist or cannot be removed. Like `Pred` and `Succ`, `Lo`, `Hi`, `Frac`, `Concat`, `HexStr` and `BinStr` always take arguments, so a variable of one of those names is still the program's own.
- Memory: `New`, `Dispose` (`Dispose(p)` sets `p` to nil, and every other variable that held the same pointer too, so `q := p; Dispose(p)` leaves `q = nil`; Free Pascal leaves `q` holding the freed address. A copy kept in a record field or array element is not set to nil, and using it is a run-time error, not a read of freed memory. `Dispose` of a pointer already disposed is a run-time error); `GetMem(P, Size)` and `AllocMem(Size)` allocate a block of as many elements as `Size` bytes hold of what `P` points to, `ReallocMem(P, Size)` changes its size and keeps what is in it, and `FreeMem(P)` gives it back; `P[i]`, `P + 1` and `Inc(P)` go through it, and a use past its end is a run-time error. `GetMem(Size)` gives an untyped pointer that takes the type it is assigned to. `FillChar(X, Count, Value)` fills `Count` bytes, which must be a whole number of elements (`SizeOf(a)` fills it all), of an array or record (from `a[i]`, or from `P^` or `P[i]` for a pointer into an array, on) with the byte pattern `Value`, read back as each element's type. `FillChar(S[I], N, C)` sets N of a string's characters, but a `#0` fill there is refused, since a string cannot hold `#0` (use an array of `Char`). `FillChar(S, Count, C)` on a whole `string[N]` or `ShortString` fills its length byte and characters as Free Pascal does (`FillChar(S, SizeOf(S), ' ')` gives 32 blanks, `FillChar(S, 4, #3)` a string of three #3); a count past the string's bytes is a run-time error. These are cells of the VM, not raw bytes. `Write` and `WriteLn` refuse a pointer other than a `PChar` at compile time, as Free Pascal does; write what it points to, or `PtrUInt(P)` for the address.
- Bytes: `CompareByte`, `CompareWord`, `CompareDWord` and `CompareChar(A, B, N)` compare two buffers and give -1, 0 or 1, `IndexByte`, `IndexWord`, `IndexDWord` and `IndexChar(A, N, X)` find a value and give where it is, counted from 0, or -1, and `FillByte`, `FillWord` and `FillDWord(A, N, X)` fill one.
- `ReadStr(S, A, B, ...)` reads from a string what `Read` reads from a file, and `WriteStr(S, A, B:4, ...)` writes to one what `Write` does.
- Bit routines from Free Pascal's System unit, with the width in the name: `BsfByte`/`BsfWord`/`BsfDWord`/`BsfQWord` and the `Bsr` forms (index of the lowest or highest set bit, 255 when none is set), `RolByte` .. `RolQWord` and `RorByte` .. `RorQWord` (rotate by an optional count, 1 by default), `SarShortInt`, `SarSmallInt`, `SarLongInt`, `SarInt64` (arithmetic shift right), `PopCnt` (set bits, at the argument's own width) and `SwapEndian` (byte order reversed, at the argument's own width). `Swap(X)` with one argument is Free Pascal's function: X's two halves exchanged (the bytes of a Word or SmallInt, the words of a LongInt, the dwords of an Int64 or QWord); `Swap(A, B)` with two exchanges two variables.
- Time: `GetTickCount` and `GetTickCount64` give milliseconds on a monotonic clock, for measuring intervals.
- Hardware: `SystemInfo` returns the machine's CPUs, memory, NUMA nodes and GPUs as `key=value` lines, and `SystemInfo('cpu.performance')` one value, so a program can choose how many threads to start. Hold the whole text in an `AnsiString`, since it runs past 255 characters. The keys are listed in pscal-core's `docs/pscal_vm_builtins.md`.
- Console/text: `GotoXY`, `TextColor`, `TextBackground`, `ClrScr`, `ClrEol`, `InsLine`, `DelLine`, `Window`, `WhereX`, `WhereY`, `ReadKey`. `Window(X1, Y1, X2, Y2)` makes a part of the screen the one that the others work in: `GotoXY(1, 1)` is its corner, text wraps at its right edge, and it scrolls by itself while the rest stays. `ClrScr`, `ClrEol` and new lines take the background colour in force. `ReadKey` gives `#0` when the input has ended, so a loop that waits for one key should also stop at `#0`. It reads the keys themselves, not what `Eof` or `Read` have already taken into the input's buffer. A program that calls `ReadKey`, `KeyPressed` or `GotoXY` anywhere doesn't show what is typed while it works; in any other program what is typed is shown, can be corrected, and may be Ctrl-D, as in every terminal program.
- Concurrency (see below): `spawn`, `join`, `mutex`, `rcmutex`, `lock`, `unlock`, `destroy`.
- SDL-based graphics/sound (when built with `-DSDL=ON`): e.g., `InitGraph`, `InitGraph3D`, `CloseGraph`, `CloseGraph3D`, `UpdateScreen`, `GLClearColor`, `GLClear`, `GLClearDepth`, `GLMatrixMode`, `GLLoadIdentity`, `GLTranslatef`, `GLRotatef`, `GLScalef`, `GLBegin`/`GLEnd`, `GLColor3f`, `GLColor4f`, `GLVertex3f`, `GLNormal3f`, `GLLineWidth`, `GLDepthMask`, `GLDepthFunc`, `GLEnable`, `GLDisable`, `GLCullFace`, `GLShadeModel`, `GLLightfv`, `GLMaterialfv`, `GLMaterialf`, `GLColorMaterial`, `GLBlendFunc`, `GLViewport`, `GLDepthTest`, `GLSwapWindow`, `GLSetSwapInterval`, `SetRGBColor`, `DrawLine`, `FillRect`, `FillCircle`, `CreateTexture`, `UpdateTexture`, `DestroyTexture`, text helpers like `InitTextSystem(FontFileName, FontSize)`, `OutTextXY`, and audio: `InitSoundSystem`, `LoadSound`, `PlaySound`, `IsSoundPlaying`, `FreeSound`, `QuitSoundSystem`.
Note: SDL built-ins are available only in SDL-enabled builds. Headless CI typically skips these routines.

`Odd(x)` returns `True` when an integer-compatible value is odd and `False`
when it is even. Example:

```pascal
if Odd(r + c) then
  WriteLn('checkerboard square');
```

### **Threading and Synchronization**

The VM provides lightweight threads and mutexes for safe concurrency.

Thread lifecycle
- `spawn <ProcIdent>`: starts a new thread running a parameterless procedure, returns an `integer` thread id.
- `join <tid>`: blocks until the target thread finishes.
  `join` and `spawn` are reserved words, but a program may declare a
  routine named `Join` or `Spawn` (a record's method included), as Free
  Pascal programs do; from that declaration on, the word is that routine's
  name and the statement is not available.

Mutex APIs
- `mutex(): integer`: create a standard (non-recursive) mutex; returns an id.
- `rcmutex(): integer`: create a recursive mutex (same thread may re‑acquire).
- `lock(<mid>)`: acquire the mutex with id `<mid>` (blocks until available). A
  program's own routine named `Lock` or `Unlock` is called instead, and so is
  one named `Mutex`, `RcMutex`, `Destroy`, `CreateThread`, `WaitForThread`,
  `Printf`, `AssignFile` or `CloseFile`.
- `unlock(<mid>)`: release a previously acquired mutex.
- `destroy(<mid>)`: permanently free the mutex; its id may be reused by future `mutex/rcmutex` calls.

Semantics and notes
- Threads share global variables. Use mutexes to protect shared state.
- `spawn` expects a parameterless procedure. Pass data through globals or pre‑initialized structures.
- Recursive mutexes are useful when helpers invoked under a lock need to acquire the same mutex.
- A run-time error in a thread ends that thread: its message is printed and the main program goes on. The program then ends with the exit status the error would have had there (200 for a division by zero, 201 for a range check), not with 0, unless it calls `Halt(n)` or sets a nonzero `ExitCode`. An exception that no `try` in its thread takes ends the whole program, with status 217.
- A typical pattern is: create → lock/unlock as needed → destroy.

Extended helpers (procedure pointers)

In addition to `spawn`/`join`, the following helpers support passing data to a new thread:

- `CreateThread(@Proc, argPtr: Pointer = nil): Thread` – spawn a new thread that calls `Proc`, passing `argPtr` as its first (and only) parameter.
- Free Pascal's thread routines: `BeginThread(@Func, P, ThreadId, StackSize)` with the last three optional (the stack size is not used), `WaitForThreadTerminate(Id, Timeout)`, which gives the function's result and, as in Free Pascal on Unix, does not use the timeout, `CloseThread`, `ThreadSwitch`, `GetCurrentThreadId`, and `InitCriticalSection`, `EnterCriticalSection`, `LeaveCriticalSection` and `DoneCriticalSection` on a `TRTLCriticalSection`. `cthreads` may be in the `uses` clause and is not needed.
- `InterlockedIncrement`, `InterlockedDecrement`, `InterlockedExchange`, `InterlockedExchangeAdd` and `InterlockedCompareExchange`, with their `64` forms: one atomic step on an integer variable.
  `InterlockedIncrement(v)` and `InterlockedDecrement(v)` return the new value; `InterlockedExchange(v, new)` and `InterlockedExchangeAdd(v, n)` return the old one; `InterlockedCompareExchange(v, new, comparand)` stores `new` only if `v = comparand` and returns the old value. The `64` forms take an `Int64` variable.
- `BeginThread(@F, P [, Id [, Stack]])` takes a `function(p: Pointer): PtrInt` and returns a handle; `Id` is a `TThreadID` variable. `WaitForThreadTerminate` returns the function's result, and `CloseThread` after it is harmless. `CreateThread` takes a `procedure(p: Pointer)`; `Pointer(5)` is how to pass an integer.
- `EnterCriticalSection` may be repeated by the same thread (it counts); leave it that many times.
- `join` on a finished thread or an unknown id does nothing; `WaitForThread` on a thread that has been waited for already returns 0. `unlock` on a mutex the thread has not locked is a run-time error (`Mutex 0 is not locked by this thread`).
- `ThreadStatsCount` and `ThreadStats` count only thread-pool workers, not threads made with `BeginThread`, `CreateThread` or `spawn`.
- `spawn(procedure begin ... end)` – shorthand for spawning a parameterless
  anonymous nested procedure. Captures are retained for the worker thread just
  like other escaping closures.
- `WaitForThread(t: Thread): Integer` – wait for completion of the given thread handle. It returns 0, or 1 if a run-time error ended the thread.

Examples

Spawn and join:
```pascal
procedure Worker; begin (* do work *) end;
var tid: integer;
begin
  tid := spawn Worker;
  join tid;
end.
```

Mutex for shared counter:
```pascal
var counter, mid: integer;

procedure IncWorker;
var i: integer;
begin
  for i := 1 to 100 do begin
    lock(mid);
    counter := counter + 1;
    unlock(mid);
  end;
end;

var t1, t2: integer;
begin
  counter := 0;
  mid := mutex();
  t1 := spawn IncWorker; t2 := spawn IncWorker;
  join t1; join t2;
  destroy(mid);
  WriteLn(counter);  { expected 200 }
end.
```

### **Example Code**

Here is a simple "Hello, World!" program to demonstrate the language's syntax:

```pascal
program HelloWorld;

begin
  WriteLn('Hello, World!');
end.
```
Address-of (`@`)

The `@` operator yields the address of a procedure or function identifier as a pointer value. Example:

```pascal
procedure Handler; begin end;
var p: pointer;
begin
  p := @Handler;
end.
```

`@` also takes the address of a variable, an array element or a record field,
giving a pointer that reads and writes it:

```pascal
var x: Integer; p: ^Integer; a: array[1..3] of Integer;
begin
  p := @x;    p^ := 5;        // x is 5
  p := @a[2]; p^ := p^ + 1;   // a[2] is one more
end.
```

A pointer to an element of an array, static or dynamic, can be indexed: after
`p := @a[k]`, `p[i]` is `a[k + i]`. It is checked against the array's bounds,
and it stays good for as long as `p` is kept, also after the routine whose local
the array was has returned.

`Pointer(n)` and `PtrInt(p)` convert between integers and pointers, as a program
does to hand a number to a thread. `PtrInt(Pointer(n))` is `n` again. A pointer
made from a number has no target: reading or writing through it is a run-time
error, so address arithmetic such as `PByte(PtrUInt(p) + 1)^` does not work; use
`p[1]`.

Procedure and function pointers

Declare procedure/function pointer types using `procedure (...)` or `function (...): <Type>` in a type definition. Assign with `@Name` and call indirectly:

```pascal
type
  PProc = procedure();
  PInc  = function(x: Integer): Integer;

procedure Hello; begin writeln('hi'); end;
function Inc1(x: Integer): Integer; begin Inc1 := x + 1; end;

var p: PProc; f: PInc; n: Integer;
begin
  p := @Hello; p();  // or just p; for parameterless
  f := @Inc1; n := f(41); writeln(n);
end.
```

Assignments and parameter passing perform signature checks (arity and simple parameter/return types).

A value of `procedure(const S: string; L: Integer = 1)` and one of the same type
without the default assign to each other both ways; the default comes from the
type of the variable you call through (`a := b; a('w')` calls with `L = 1`).

`f = g` is TRUE for two plain `@Routine` values of the same routine and for two
copies of the same closure. A closure compared with a plain routine value
(`h = @Five`) is FALSE, unless the closure captures nothing and is that routine.

An anonymous literal that reads a `for` variable sees the one shared variable:
three closures made in `for i := 1 to 3` all see its final value, 3. A record copy
(`b := a`) shares its closures' captured variables. A field holding a procedure
is called as `p^.tick;`, `a.peek` or `p^.peek()`. A nested routine may be
declared `forward` inside another routine.

See also
- A compact, runnable demo combining procedure/function pointers (including indirect calls) with the new thread helpers is available at `examples/base/ThreadsProcPtrDemo` (in this repository; `components/pascal/examples/base/ThreadsProcPtrDemo` in the PSCAL umbrella).
