import Rule30.ForwardLoomBobbinPass

/-! Recycle the older records indefinitely or drain them on
the very same periodic schedule, depending on the daughter. -/
namespace Rule30.ForwardLoom.Bobbin

def last (d : Nat) := 4*span d+(d+1)
def halt (d : Nat) := span d+last d

variable {i : Mode} {d k : Nat}

theorem early (q : i≠.d) (l : k<span d) : track d i k=i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [track,ih (by omega),op,Nat.mod_eq_of_lt (by omega),
      task,if_neg (by unfold span at l;omega)]
    split <;> simp [action,q]

theorem dead (d k : Nat) : track d .e k=.e := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [track,ih]
    cases op d k <;> rfl

theorem drain (d k : Nat) : track d .d k=if k≤d then .d else .e := by
  induction k with
  | zero => rw [if_pos (Nat.zero_le _)];rfl
  | succ k ih =>
    rw [track,ih]
    split
    · rename_i l
      rw [op,Nat.mod_eq_of_lt (by unfold span pads;omega),task,
        if_neg (by unfold pads;omega)]
      by_cases e : k=d
      · rw [if_pos e,if_neg (by omega)];rfl
      rw [if_neg e,if_pos (by omega)];rfl
    rw [if_neg (by omega)]
    cases op d k <;> rfl

theorem edge (d : Nat) (i : Mode) : track d i (span d)=cycle i := by
  by_cases q : i=.d
  · subst i
    rw [drain,if_neg (by unfold span pads;omega)];rfl
  have l : pads d<span d := by unfold span;omega
  change track d i (pads d+1)=_
  rw [track,early q l,op,Nat.mod_eq_of_lt l,task,if_pos rfl];rfl

theorem lap (d : Nat) (i : Mode) (k : Nat) :
    track d i (span d+k)=track d (cycle i) k := by
  induction k with
  | zero => exact edge _ _
  | succ k ih =>
    rw [←Nat.add_assoc,track,track,ih,
      show op d (span d+k)=op d k by unfold op;rw [Nat.add_mod_left]]

def Live (i : Mode) := i=.x ∨ i=.y

theorem liveCycle (l : Live i) : Live (cycle i) := by
  rcases l with rfl|rfl
  · exact Or.inr rfl
  exact Or.inl rfl

theorem live (l : Live i) (d k : Nat) : Live (track d i k) := by
  induction k with
  | zero => exact l
  | succ k ih =>
    rw [track]
    cases op d k
    · exact ih
    · exact liveCycle ih
    rcases ih with e|e <;> rw [e]
    · exact Or.inl rfl
    exact Or.inr rfl

theorem Live.ne (l : Live i) : i≠.e := by
  rcases l with rfl|rfl <;> decide

theorem pair (d r : Nat) : track d .x (span d*(2*r+1))=.y := by
  induction r with
  | zero => rw [Nat.mul_zero,Nat.zero_add,Nat.mul_one,edge];rfl
  | succ r ih =>
    rw [show span d*(2*(r+1)+1)=span d+(span d+span d*(2*r+1)) by
      rw [show 2*(r+1)+1=(2*r+1)+2 by omega,Nat.mul_add];omega,lap,lap]
    exact ih

theorem delay {n : Nat} (q : i≠.d) (r : i≠.e)
    (h : ∀k,track d (cycle i) k=.e ↔ n≤k) :
    ∀k,track d i k=.e ↔ span d+n≤k := by
  intro k
  by_cases l : k<span d
  · rw [early q l]
    exact iff_of_false r (by omega)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [lap,h]
  omega

theorem exhausted (d k : Nat) : track d .z k=.e ↔ last d≤k := by
  unfold last
  rw [show 4*span d+(d+1)=span d+(span d+(span d+(span d+(d+1)))) by omega]
  refine delay (by decide) (by decide) ?_ _
  refine delay (by decide) (by decide) ?_
  refine delay (by decide) (by decide) ?_
  refine delay (by decide) (by decide) ?_
  change ∀k,track d .d k=.e ↔ d+1≤k
  intro m
  rw [drain]
  split
  · exact iff_of_false (by decide) (by omega)
  exact iff_of_true rfl (by omega)

theorem terminal (d k : Nat) : track d .w k=.e ↔ halt d≤k :=
  delay (by decide) (by decide) (exhausted d) k

theorem count (d : Nat) : 5*halt d=26*pads d+22 := by unfold halt last span pads;omega

end Rule30.ForwardLoom.Bobbin
