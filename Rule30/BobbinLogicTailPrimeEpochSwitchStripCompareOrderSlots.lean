import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrder

/-! A stage uses independently addressed even and odd time slots.
No case split on the answer appears in its program. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order

def Cell.stream (c : Cell) : Nat → List Commands.Op
  | 0 => []
  | i+1 => c.stream i ++ (c.pulse i).code

def Cell.program (c : Cell) := c.stream c.width

theorem length (c : Cell) (n : Nat) : (c.stream n).length=8*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Cell.stream,List.length_append,eight,ih];omega

theorem duration (c : Cell) : c.program.length=c.ticks := by
  rw [Cell.program,length,Cell.ticks,Cell.width]
  omega

theorem starts (c : Cell) : ∃xs,c.program=(false,false)::xs := by
  have g (n : Nat) : ∃xs,c.stream (n+1)=(false,false)::xs := by
    induction n with
    | zero =>
      rw [Cell.stream,Cell.stream,List.nil_append]
      exact begins _
    | succ n ih =>
      obtain ⟨xs,e⟩ := ih
      rw [Cell.stream,e,List.cons_append]
      exact ⟨_,rfl⟩
  rw [Cell.program,show c.width=(c.width-1)+1 by unfold Cell.width;omega]
  exact g _

def phase (c : Cell) (q : Bool) (i : Nat) (v : Four) :=
  if i≤2*c.a then
    if i≤2*c.b+1 then loaded q v else v=carry ((!q) ^^ c.flag)
  else
    if i≤2*c.b+1 then clear v else v=carry (c.next q)

theorem progress {c : Cell} {q : Bool} {i : Nat} {v : Four} (h : phase c q i v) :
    phase c q (i+1) (fire (c.pulse i) v) := by
  unfold phase at h ⊢
  unfold Cell.pulse
  by_cases f : i=2*c.a
  · rw [if_pos f,if_neg (by omega)]
    rw [if_pos (by omega)] at h
    by_cases l : c.a≤c.b
    · rw [if_pos (by omega)] at h
      rw [if_pos (by omega)]
      exact leftFirst h _
    rw [if_neg (by omega)] at h
    rw [if_neg (by omega),h,Cell.next,if_neg l,leftLast]
  rw [if_neg f]
  by_cases g : i=2*c.b+1
  · rw [if_pos g]
    by_cases l : c.a≤c.b
    · rw [if_neg (by omega),if_pos (by omega)] at h
      rw [if_neg (by omega),if_neg (by omega),Cell.next,if_pos l]
      exact rightLast h _
    rw [if_pos (by omega),if_pos (by omega)] at h
    rw [if_pos (by omega),if_neg (by omega)]
    exact rightFirst h _
  rw [if_neg g]
  by_cases a : i≤2*c.a
  · rw [if_pos a] at h
    rw [if_pos (by omega)]
    by_cases b : i≤2*c.b+1
    · rw [if_pos b] at h
      rw [if_pos (by omega)]
      exact waitLoaded h
    rw [if_neg b] at h
    rw [if_neg (by omega),h,waitCarry]
  rw [if_neg a] at h
  rw [if_neg (by omega)]
  by_cases b : i≤2*c.b+1
  · rw [if_pos b] at h
    rw [if_pos (by omega)]
    exact waitClear h
  rw [if_neg b] at h
  rw [if_neg (by omega),h,waitCarry]

theorem allSlots (c : Cell) {q : Bool} {v : Four} (h : loaded q v) (n : Nat) :
    phase c q n ((c.stream n).foldl step v) := by
  induction n with
  | zero =>
    rw [phase,if_pos (Nat.zero_le _),if_pos (Nat.zero_le _)]
    exact h
  | succ n ih =>
    rw [Cell.stream,List.foldl_append]
    exact progress ih

theorem finish (c : Cell) {q : Bool} {v : Four} (h : loaded q v) :
    c.program.foldl step v=carry (c.next q) := by
  have g := allSlots c h c.width
  rw [phase,if_neg (by unfold Cell.width;omega),if_neg (by unfold Cell.width;omega)] at g
  exact g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order
