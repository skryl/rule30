import Rule30.TagRelayVetoPort

/-! Six post-contact maps. Each certificate lists base-three opcodes
with an initial run of complete nine-spin periods. -/
namespace Rule30.TagRelay.Veto
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Head (outlet replaceFirst)

abbrev Mode := Fin 6
def post (m : Mode) (i : Value) : Value :=
  ([[0,1,2,3,0,1,2,3],
    [4,4,4,4,6,5,5,7],
    [2,2,2,2,4,5,6,3],
    [3,3,3,3,4,5,6,3],
    [4,5,6,3,3,3,6,3],
    [6,6,6,6,4,5,3,3]] : List (List Value))[m.val]![i.val]!

def digits (m : Mode) : String :=
  ["010021000220120010002022",
   "0000022000122101210",
   "22222000012122001",
   "0020000010000211121",
   "010001102201121",
   "2000010020100022121"][m.val]!

def code (m : Mode) : Code :=
  List.replicate (9*(if m=0 then 15 else 16)) 0 ++ Hub.keys (digits m)

set_option maxHeartbeats 20000000
set_option maxRecDepth 6000

private theorem still (n : Nat) (u : Phase) :
    Holly.apply (List.replicate (9*n) 0) u=u := by
  have h : ∀v : Phase,Holly.apply (List.replicate 9 0) v=v := by decide +kernel
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,←List.replicate_append_replicate,Holly.apply.add,ih,h]

theorem duration (m : Mode) : cost (code m)=189 := by decide +revert +kernel

theorem effect (m : Mode) (i : Value) :
    Holly.apply (code m) (outlet i)=entry (post m i) := by
  rw [code,Holly.apply.add,still]
  decide +revert +kernel

def back (m : Mode) : Head.Return := ⟨post m,code m,duration m,effect m⟩

def test (m : Mode) (i : Value) : Bool :=
  match m.val with
  | 0 => Hub.second i
  | 1 => !Hub.second i && Hub.third i
  | 2 => i==7
  | 3 => i==6
  | 4 => i==4 || i==5
  | _ => i==6

def contact (m : Mode) := readout (test m) (back m)

theorem action (m : Mode) (i : Value) :
    (contact m).control.next i=post m (replaceFirst i (test m i)) := rfl

theorem write {x y : Row} {m : Mode} {i : Value}
    (h : Radix.Station.Round x i (contact m).control y) (v : Bool) :
    Packet (run (Hub.replace (run x 66987) 1184 v) 2550) y (post m (replaceFirst i v)) :=
  force (o:=test m) (f:=back m) h v

end Rule30.TagRelay.Veto
