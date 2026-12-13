program UnicodePrintfFormat;

var
  fmt: UnicodeString;
  value: UnicodeString;
begin
  fmt := 'fmt=%s'#10;
  value := '雪';
  Printf(fmt, value);
end.
