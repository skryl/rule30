import Rule30.HiddenTileWillowUpdate

/-! Two independent data cells in every packet. A push drops
the first slot, copies the second slot to the first, then
stores the new raw outcome in the second. -/
namespace Rule30.HiddenTile.Willow
open Two.Feedback.Five (packet Held)
open Recurrent (frame)

def pair (a b : Bool) : Slot := ⟨2*a.toNat+b.toNat,by cases a <;> cases b <;> decide⟩
def older (i : Slot) := decide (2≤i.val)
def newer (i : Slot) := i.val.testBit 0
def push (b : Bool) : Job where
  before i := if newer i then 3 else 0
  after s := [0,2,0,3,1][s.val]!
  datum := b

variable {x y : Row} {a b c : Bool} {i : Slot} {q : Job}

theorem pair.left (a b : Bool) : older (pair a b)=a := by cases a <;> cases b <;> rfl
theorem pair.right (a b : Bool) : newer (pair a b)=b := by cases a <;> cases b <;> rfl

theorem cells (h : Held x y (encode i)) : x 4=older i ∧ x 7=newer i := by
  have p := h.data 4 (by decide)
  have z := h.data 7 (by decide)
  change (packet (encode i)).testBit 4=x 4 at p
  change (packet (encode i)).testBit 7=x 7 at z
  rw [←p,←z]
  exact (by decide : ∀i : Slot,(packet (encode i)).testBit 4=older i ∧
    (packet (encode i)).testBit 7=newer i) i

theorem push.apply (b c : Bool) (i : Slot) :
    (push b).apply c i=pair (newer i) c := by decide +revert

theorem push.pass (b : Bool) (i : Slot) :
    (push b).pass i=pair (newer i) b := push.apply b b i

theorem Start.shift (g : Start x i (push b) y) :
    frame x 32 4=x 7 ∧ (frame x 32 7=true ↔ occupied (observe x)) := by
  rw [(cells g.step).1,(cells g.step).2,(cells g).2,push.pass,pair.left,pair.right,g.raw.value]
  exact ⟨rfl,Iff.rfl⟩

end Rule30.HiddenTile.Willow
