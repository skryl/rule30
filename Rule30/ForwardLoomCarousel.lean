import Rule30.HiddenTileHolly
import Rule30.ForwardLoomBraidScanGate

/-! A three-input Rule 110 gate with three live, individually editable
operands. The moving Holly register passes each operand through four
contacts, one for each possible pair of other bits. -/
namespace Rule30.ForwardLoom.Carousel
open HiddenTile.Holly
open Braid.Scan (rule110)

abbrev Pair := Fin 4

def slot (b c : Bool) : Pair := ⟨2*b.toNat+c.toNat,by cases b <;> cases c <;> decide⟩
def bits (a b c : Bool) : Value :=
  ⟨4*a.toNat+2*b.toNat+c.toNat,by cases a <;> cases b <;> cases c <;> decide⟩
def keys (s : String) : Code :=
  s.toList.map fun c => if c='1' then 1 else if c='2' then 2 else 0

def send (p : Pair) : Code := keys ([
  "000002200010000010020002000100200010020000",
  "0000022000100200010020002000100100220000",
  "000001002000100100222000100222000100",
  "002200010010020001002200010022000100"][p.val]!)

def getBack (p : Pair) : Code := keys ([
  "0000200010020001002222220000000",
  "000000020001000001001001001000000",
  "0000000000010010000010020000001000000",
  "000002000100100100100200020000000"][p.val]!)

def arrive (p : Pair) (a b c : Bool) : Phase :=
  ([
    [3,1,4,2,0,6,8,5],
    [1,3,2,4,8,0,6,5],
    [1,2,3,4,8,7,0,5],
    [1,4,2,3,5,7,8,0]
  ][p.val]!)[(bits a b c).val]!

def turn : Code := keys "00000000100200010000010022220001001000000"
def solve : Code := keys "002010010000020120000000"
def erase : Code := keys "0000000020000000020121000"

set_option maxRecDepth 6000
set_option maxHeartbeats 20000000

theorem sendCost : ∀p : Pair,cost (send p)=70 := by decide +kernel
theorem backCost : ∀p : Pair,cost (getBack p)=55 := by decide +kernel
theorem turnCost : cost turn=71 := by decide +kernel
theorem solveCost : cost solve=42 := by decide +kernel
theorem eraseCost : cost erase=39 := by decide +kernel

theorem sent : ∀p : Pair,∀a b c : Bool,
    act 0 (apply (send p) (entry (bits a b c)))=arrive p a b c := by decide +kernel
theorem back : ∀p : Pair,∀a b c : Bool,
    apply (getBack p) (arrive p a b c)=entry (bits a b c) := by decide +kernel

theorem before : ∀a b c : Bool,apply (send (slot b c)) (entry (bits a b c))=
    if a then 8 else 2 := by decide +kernel
theorem active : ∀a b c : Bool,arrive (slot b c) a b c=if a then 0 else 3 := by decide +kernel
theorem visible : ∀p : Pair,∀a b c : Bool,
    7<width (arrive p a b c) ∧ (data (arrive p a b c)).testBit 7=a := by decide +kernel

theorem rotate : ∀a b c : Bool,
    apply turn (entry (bits a b c))=entry (bits b c a) := by decide +kernel
theorem compute : ∀a b c : Bool,
    apply solve (entry (bits a b c))=entry (bits b c (rule110 a b c)) := by decide +kernel
theorem clear : ∀a b c : Bool,
    apply erase (entry (bits a b c))=entry (bits a b false) := by decide +kernel

theorem digits : ∀a b c : Bool,(bits a b c).val.testBit 2=a ∧
    (bits a b c).val.testBit 1=b ∧ (bits a b c).val.testBit 0=c := by decide +kernel

end Rule30.ForwardLoom.Carousel
