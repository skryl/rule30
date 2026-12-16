import Rule30.HiddenTileHollyFourRingCore

/-! Program choice changes only the number of rotations before the
same fixed circuit. The diagnostic flip at offset 21 changes the
write for precisely one input. It never changes a waiting slot. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Ring
open Recurrent (frame frame_add)

def startSteps (copy : Bool) := if copy then 1 else 9
def cost (copy : Bool) := 16+(startSteps copy+83)
def finish (copy : Bool) (y : Row) := carry (startSteps copy) (circuit y)
def setup (copy : Bool) (y : Row) := carry 16 (finish copy y)
def opposite (i : Nibble) : Nibble := ⟨(i.val+8)%16,Nat.mod_lt _ (by decide)⟩
def change (i : Nibble) : Nibble := if i=4 then 12 else i

variable {x y : Row} {i : Nibble} {op : Bool}

theorem rotate (i : Nibble) :
    shiftBy (code (opposite i)) 9=shiftBy (code i) 1 ∧
    turn false (opposite i)=turn true i := by
  decide +revert +kernel

theorem selected (g : Stored x (finish op y) i) :
    Stored (frame x (startSteps op+83)) y (turn op i) := by
  have v := loop (k:=startSteps op) (y:=circuit y) g
  rw [frame_add]
  cases op with
  | false => exact routeCore v
  | true =>
    rw [←(rotate i).2]
    apply routeCore
    rw [(rotate i).1]
    exact v

theorem transfer (g : Stored x (setup op y) i) :
    Stored (frame x (cost op)) y (turn op i) := by
  rw [cost,frame_add]
  exact selected (cycles (n:=1) (y:=finish op y) g)

theorem alias (i : Nibble) : update (code i)=code (change i) := by
  decide +revert +kernel

theorem switched (g : Stored x (setup op y) i) :
    Stored (frame (switch x) (cost op)) y (turn op (change i)) := by
  have v := turnEdited (y:=finish op y) g
  rw [alias] at v
  rw [cost,frame_add]
  exact selected v

theorem slots (op : Bool) (i : Nibble) :
    a (turn op i)=b i ∧ b (turn op i)=c i ∧ c (turn op i)=d i ∧
    d (turn op i)=write op i := by decide +revert +kernel

theorem effect (op : Bool) (i : Nibble) :
    a (turn op (change i))=a (turn op i) ∧
    b (turn op (change i))=b (turn op i) ∧
    c (turn op (change i))=c (turn op i) ∧
    (d (turn op (change i))≠d (turn op i) ↔ i=4) := by decide +revert +kernel

theorem independent (op : Bool) (i : Nibble) :
    write op (opposite i)≠write op i ↔ i=4 ∨ i=12 := by
  decide +revert +kernel

theorem early (g : Stored x (setup op y) i) (h : i=4 ∨ i=12) : x 21=a i := by
  exact (g.word 21 (by have := (visible (code i)).1;omega)).symm.trans
    (by rcases h with rfl|rfl <;> decide)

end Rule30.HiddenTile.Holly.Home.Four.Ring
