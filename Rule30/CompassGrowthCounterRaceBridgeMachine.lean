import Rule30.CompassGrowthCounterRaceBridgeCode

/-!
One two-counter table over X≤Y. Pairwise debits test equality.
Move the entire remainder Y−X into X using the same wave.
The growing phase transfers the difference back and forth,
adding a unit at each subsequent return.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge

inductive Label where
  | start | pair | last | collect | pay
  | back (east : Bool) | give (east : Bool) | more (east : Bool)
  | stop
  deriving DecidableEq, Repr

def program : Label → Two.Instr Label
  | .start => .decX .pair .last
  | .pair => .decY .start .stop
  | .last => .decY .pay .stop
  | .collect => .decY .pay (.back false)
  | .pay => .incX .collect
  | .back d => if d then .decY (.give d) (.more d) else .decX (.give d) (.more d)
  | .give d => if d then .incX (.back d) else .incY (.back d)
  | .more d => if d then .incX (.back (!d)) else .incY (.back (!d))
  | .stop => .halt

abbrev State := Two.Config Label
abbrev single := Two.step program
abbrev done := Two.stopped program

def down (x y i : Nat) : State := ⟨.start,x-i,y-i⟩
def paired (x y i : Nat) : State := ⟨.pair,x-i-1,y-i⟩
def spend (q i : Nat) : State := ⟨if i=0 then .last else .collect,i,q-i⟩
def grant (q i : Nat) : State := ⟨.pay,i,q-i-1⟩
def stop : State := ⟨.stop,0,0⟩

def frame (d : Bool) (pc : Label) (u v : Nat) : State :=
  ⟨pc,if d then v else u,if d then u else v⟩
def back (d : Bool) (q i : Nat) := frame d (.back d) (q-i) i
def give (d : Bool) (q i : Nat) := frame d (.give d) (q-i-1) i
def more (d : Bool) (q : Nat) := frame d (.more d) 0 q

variable {x y i q : Nat} (d : Bool)

theorem nextX (h : i<x) (y : Nat) : single (down x y i)=paired x y i := by
  simp [single,Two.step,program,down,paired,Nat.sub_ne_zero_of_lt h]

theorem nextY (x : Nat) (l : i<y) : single (paired x y i)=down x y (i+1) := by
  simp [single,Two.step,program,down,paired,Nat.sub_ne_zero_of_lt l,Nat.sub_sub]

theorem emptyX (x y : Nat) : single (down x y x)=spend (y-x) 0 := by
  simp [single,Two.step,program,down,spend]

theorem takeUnit (h : i<q) : single (spend q i)=grant q i := by
  by_cases u : i=0 <;> simp [single,Two.step,program,spend,grant,if_pos,if_neg,u,
    Nat.sub_ne_zero_of_lt h] <;> omega

theorem paid (q i : Nat) : single (grant q i)=spend q (i+1) := by
  simp [single,Two.step,program,spend,grant,Nat.sub_sub]

theorem tie : single (spend 0 0)=stop := rfl

theorem enough (h : 0<q) : single (spend q q)=back false q 0 := by
  simp [single,Two.step,program,spend,back,frame,Nat.ne_of_gt h]

theorem back_step (h : i<q) : single (back d q i)=give d q i := by
  cases d <;> simp [single,Two.step,program,back,give,frame,Nat.sub_ne_zero_of_lt h]

theorem give_step (q i : Nat) : single (give d q i)=back d q (i+1) := by
  cases d <;> simp [single,Two.step,program,give,back,frame,Nat.sub_sub]

theorem more_step (q : Nat) : single (back d q q)=more d q := by
  cases d <;> simp [single,Two.step,program,back,frame,more]

theorem bonus_step (q : Nat) : single (more d q)=back (!d) (q+1) 0 := by
  cases d <;> rfl

theorem live (c : State) : done c ↔ c.pc=.stop := by
  unfold done Two.stopped
  cases c.pc <;> simp [program] <;> split <;> simp

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
