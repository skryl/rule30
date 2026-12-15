import Rule30.TwoQuickWitness

/-!
The three-sample rule is optimal among fixed-lag predicates over
sites 1 and 2. A nonhalting execution realizes every binary pair
at any two distinct spacetime points, up to a common time shift.
-/
namespace Rule30.Two.Quick.Sparse

def origins : List Nat :=
  [0,12,4,22,8,18,356,15,11,47,10,35,321,331,312,302,21,31,3]

def matching (x : Nat) (z : Bool) :=
  if z then x else x ^^^ (2^720-1)

/-- Bit d certifies some origin i with the requested pair at lag d. -/
def choices (b c a z : Bool) : List Nat → Nat
  | [] => 0
  | i::w =>
    let rest := choices b c a z w
    if i<480 ∧ (sample b).testBit i=a
    then rest ||| matching (sample c >>> i) z else rest

set_option exponentiation.threshold 1024

private theorem checkedPairs :
    ∀ b c a z : Bool, choices b c a z origins % 2^720 =
      (2^720-1) ^^^ (if b=c ∧ a≠z then 2^0 else 0) := by
  decide +kernel

theorem chosen {b c a z : Bool} {d : Nat} (l : d<720) {w : List Nat}
    (h : (choices b c a z w).testBit d=true) :
    ∃ i, i<480 ∧ (sample b).testBit i=a ∧ (sample c).testBit (i+d)=z := by
  induction w with
  | nil => simp [choices] at h
  | cons i w ih =>
    rw [choices] at h
    split at h
    next e =>
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with f|f
      · exact ih f
      refine ⟨i,e.1,e.2,?_⟩
      cases z
      · rw [matching,if_neg (by decide),Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
          decide_eq_true l,Bool.xor_true,Nat.testBit_shiftRight] at f
        simpa using f
      rw [matching,if_pos rfl,Nat.testBit_shiftRight] at f
      exact f
    exact ih h

theorem arbitrary (b c a z : Bool) (d : Nat) (h : d≠0 ∨ b≠c ∨ a=z) :
    ∃ t, run (board 0 1) t (site b)=a ∧ run (board 0 1) (t+d) (site c)=z := by
  have g : lag d≠0 ∨ b≠c ∨ a=z := by unfold lag;split <;> simp_all
  have l := lag_lt d
  have v := congrArg (fun n : Nat => n.testBit (lag d)) (checkedPairs b c a z)
  dsimp only at v
  rw [Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true l,
    Bool.true_and] at v
  have y : (choices b c a z origins).testBit (lag d)=true := by
    rw [v]
    split
    next p =>
      have j : 0≠lag d := fun e => g.elim (fun x => x e.symm) (fun y => y.elim (fun u => u p.1) (fun v => p.2 v))
      rw [Nat.testBit_two_pow,decide_eq_false j]
      rfl
    simp
  obtain ⟨i,k,p,q⟩ := chosen l y
  refine ⟨1440+i,?_⟩
  rw [sampled _ _ (by omega),delayed _ _ _ k]
  exact ⟨p,q⟩

/-- Even the lag and both column choices can be arbitrary. -/
theorem no_pair (b c : Bool) (d : Nat) (f : Bool → Bool → Prop) :
    ¬∀ x y, (∃ t, f (run (board x y) t (site b)) (run (board x y) (t+d) (site c))) ↔
      Halts (Two.step program) (stopped program) (source x y) := by
  intro h
  obtain ⟨t,q⟩ := (h 0 0).mpr ((classification 0 0).mpr rfl)
  have g : d≠0 ∨ b≠c ∨
      run (board 0 0) t (site b)=run (board 0 0) (t+d) (site c) := by
    by_cases l : d=0
    · by_cases m : b=c
      · simp [l,m]
      exact .inr (.inl m)
    exact .inl l
  obtain ⟨s,u,v⟩ := arbitrary _ _ _ _ _ g
  have a := (h 0 1).mp ⟨s,by rwa [u,v]⟩
  exact absurd ((classification 0 1).mp a) (by decide)

end Rule30.Two.Quick.Sparse
