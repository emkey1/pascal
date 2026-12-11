unit FpcUnitHelper;
interface
type
  TColour = (cRed, cGreen, cBlue);
  TPair = record a, b: integer; end;
var
  PubCount: integer = 5;
  Favourite: TColour = cGreen;
procedure Bump;
function Total: integer;
implementation
var
  PrivCount: integer;
const
  Step = 3;
function Twice(n: integer): integer;
begin
  Twice := n * 2;
end;
procedure Bump;
begin
  PrivCount := PrivCount + Step;
  PubCount := PubCount + 1;
end;
function Total: integer;
begin
  Total := 100 + Twice(PrivCount) + PubCount;
end;
begin
  PrivCount := 10;
end.
