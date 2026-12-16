import Rule30.MovingReelLine
import Rule30.HiddenTileHolly

/-! At tick 80 the physical phase carries the actual earlier
output on its middle digit. The other two digits equal one. -/
namespace Rule30.MovingReel
open Packet
open HiddenTile

def digits (a b c : Bool) : Holly.Value :=
  ⟨4*a.toNat + 2*b.toNat + c.toNat, by cases a <;> cases b <;> cases c <;> decide⟩

def inlet (f : Bool) := digits true f true

def enter (x : Row) : Row := fun j => x (j-34)

def layout (a b c : Bool) (y : Row) : Row := fun i =>
  if i< -114 then preload y i else if i<57 then (rail a b c).testBit (i+114).toNat else false

theorem linked (a b c : Bool) (y : Row) : Linked (layout a b c y) y a b c := by
  constructor
  · intro i l
    rw [layout,if_neg (by omega),if_pos (by omega)]
    congr 1
    omega
  exact fun _ h => if_pos h

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem matched : ∀ a b c e : Bool,
    let p := Holly.entry (inlet (rule a b c ^^ e))
    Holly.width p ≤ 11 ∧ agree (Holly.width p) (evolve (mid a b c e) 69)
      (Holly.data p)=true := by decide +kernel

variable {x y : Row} {a b c : Bool}

theorem Linked.receive (h : Linked x y a b c) (e : Bool) :
    Holly.Packet (enter (run (edit (run x 11) e) 69)) y (inlet (rule a b c ^^ e)) := by
  refine ⟨h.restored e,?_⟩
  have u := matched a b c e
  have w := ((h.middle e).after (m:=11) 69 (by decide)).replace u.1 u.2
  intro i l
  rw [w i l,enter]
  congr 1
  omega

theorem Linked.packet (h : Linked x y a b c) :
    Holly.Packet (enter (run x 80)) y (inlet (run x 11 (-1))) := by
  have r := h.receive false
  have v : edit (run x 11) false=run x 11 := by
    funext i
    simp [edit]
  rw [v,←run_add,Bool.xor_false,←h.first] at r
  exact r

theorem Linked.contact (h : Linked x y a b c) :
    run x 80 (-30)=true ∧ run x 80 (-28)=run x 11 (-1) ∧ run x 80 (-27)=true := by
  have v := h.packet.cells
  cases g : run x 11 (-1) <;> rw [g] at v <;> exact v

end Rule30.MovingReel
