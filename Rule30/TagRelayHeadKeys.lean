import Rule30.TagRelayHeadRead

/-! Eight transient maps and four ordinary appendant maps.
Each map changes just the 189-command return strip following
the contact. All lead commands and crossings are shared. -/
namespace Rule30.TagRelay.Head
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home

abbrev Mode := Fin 12

def advance (m : Mode) (i : Value) : Value :=
  ([[0,1,2,3,4,5,0,1],
    [4,6,5,7,4,0,4,4],
    [6,4,4,4,4,0,5,3],
    [1,4,4,6,4,0,5,4],
    [5,2,4,4,4,0,7,4],
    [5,4,7,4,4,0,4,2],
    [4,4,1,4,4,5,4,2],
    [4,0,5,4,4,0,4,4],
    [5,6,0,2,4,6,0,2],
    [2,6,3,2,4,6,0,2],
    [6,6,1,2,4,6,0,2],
    [4,6,0,2,4,6,0,2]] : List (List Value))[m.val]![i.val]!

def digitsFor (m : Mode) : String :=
  ["000201002220010000000022000100",
   "00020002000120102210000",
   "020012200200100101000",
   "000020000001212220221010",
   "00002100222000100210000",
   "0220011202001000",
   "2211000020210000",
   "01100112002200210",
   "0100212002000000002001002100",
   "01000001020200011000100100",
   "2000201000200000010200100",
   "0100212002201221000100"][m.val]!

def spins (m : Mode) : Nat := [15,16,16,15,16,17,17,16,15,15,16,15][m.val]!
def keys (m : Mode) : Code := List.replicate (9*spins m) 0 ++ Hub.keys (digitsFor m)

set_option maxHeartbeats 40000000
set_option maxRecDepth 6000

private theorem still (n : Nat) (u : Phase) :
    Holly.apply (List.replicate (9*n) 0) u=u := by
  have h : ∀v : Phase,Holly.apply (List.replicate 9 0) v=v := by decide +kernel
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,←List.replicate_append_replicate,Holly.apply.add,ih,h]

theorem duration (m : Mode) : cost (keys m)=189 := by decide +revert +kernel

theorem effect (m : Mode) (i : Value) :
    Holly.apply (keys m) (outlet i)=entry (advance m i) := by
  rw [keys,Holly.apply.add,still]
  decide +revert +kernel

def active (m : Mode) : Return := ⟨advance m,keys m,duration m,effect m⟩

end Rule30.TagRelay.Head
