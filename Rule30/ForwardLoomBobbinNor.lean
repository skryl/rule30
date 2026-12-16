import Rule30.ForwardLoomBobbinStore

namespace Rule30.ForwardLoom.Bobbin.Logic

open HiddenTile.Ivy.Fifo (Word line config)

/-- The two payload records are separated by a literal 1011.
The final zero is significant. The tag program never changes. -/
def gate (a b : Bool) := bit a ++ [true,false,true,true] ++ bit b ++ [false]
def nor (a b : Bool) := !(a || b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem write (a b : Bool) :
    line source (gate a b) 80=[false,true,false]++bit (nor a b)++[false] := by
  cases a <;> cases b <;> rfl

theorem rotate (a b : Bool) :
    line source (gate a b) 83=bit (nor a b)++[false]++Y := by
  have v := write a b
  rw [show 83=80+1+1+1 from rfl,HiddenTile.Ivy.Fifo.tick,HiddenTile.Ivy.Fifo.tick,
      HiddenTile.Ivy.Fifo.tick,v]
  cases a <;> cases b <;> rfl

theorem outputs (a b : Bool) :
    line source (gate a b) 84=(a || b)::nor a b::[false,false,false]++Y := by
  rw [show 84=83+1 from rfl,HiddenTile.Ivy.Fifo.tick,rotate]
  cases a <;> cases b <;> rfl

/-- The two components of the freshly computed record select an
append of P on 00 and Z on each other input. -/
theorem used (a b : Bool) :
    line source (gate a b) 86=
      [false,false,false]++Y++(if nor a b then P else Z) := by
  rw [show 86=84+1+1 from rfl,HiddenTile.Ivy.Fifo.tick,HiddenTile.Ivy.Fifo.tick,outputs]
  cases a <;> cases b <;> rfl

theorem live (a b : Bool) (k : Nat) (l : k≤86) : line source (gate a b) k≠[] := by
  intro e
  have y := blank _ k (86-k) e
  rw [Nat.add_sub_of_le l,used] at y
  exact List.cons_ne_nil _ _ y

end Rule30.ForwardLoom.Bobbin.Logic
