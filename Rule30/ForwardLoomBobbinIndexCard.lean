import Rule30.ForwardLoomBobbinIndex

/-! A fixed-size code for each entry of a truth table. The two alternatives have the same growth at every level. At the requested level an entry occupies twice its original width. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Index
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000

def card (m : Nat) (b : Bool) := Twin.pair b ++ List.replicate m false
def cards (m : Nat) (f : Word) := f.flatMap (card m)

theorem cardSize (m : Nat) (b : Bool) :
    (card m b).length=m+2 ∧ (card m b).count true=1 := by
  cases b <;> simp [card,Twin.pair,List.count_replicate,Nat.add_comm] <;> omega

theorem shape (m : Nat) (f : Word) :
    (cards m f).length=(m+2)*f.length ∧ (cards m f).count true=f.length := by
  induction f with
  | nil => simp [cards]
  | cons b f ih =>
    rw [cards,List.flatMap_cons,←cards,List.length_append,List.count_append,
      ih.1,ih.2,(cardSize m b).1,(cardSize m b).2,List.length_cons,Nat.mul_succ]
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Index
