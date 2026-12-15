import Rule30.Plan.Pass

/-!
Pass boundaries for any cyclic tag program. Starting later can
only move each boundary forward. This handles a proper prefix
used to synchronize the phase before complete passes.
-/
namespace Rule30.CTS

variable {p : Program}

def frontier (c : Config p) (i : Nat) :=
  i+(iterateSource next c i).tape.length

def horizon (c : Config p) : Nat → Nat
  | 0 => 0
  | d+1 => frontier c (horizon c d)

theorem lastStep (c : Config p) (i : Nat) :
    iterateSource next c (i+1)=next (iterateSource next c i) := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih => exact ih _

theorem lengthAfter (c : Config p) :
    c.tape.length≤(next c).tape.length+1 := by
  rcases c with ⟨q, (_|⟨b,v⟩)⟩
  · exact Nat.zero_le _
  cases b <;> simp [next]

theorem frontierMono (c : Config p) {i j : Nat} (l : i≤j) :
    frontier c i≤frontier c j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i=j+1
    · rw [h];exact Nat.le_refl _
    apply Nat.le_trans (ih (by omega))
    rw [frontier,frontier,lastStep]
    have := lengthAfter (iterateSource next c j)
    omega


theorem later (c : Config p) (i j : Nat) :
    iterateSource next c (i+j)=iterateSource next (iterateSource next c i) j := by
  induction i generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add];exact ih _

theorem firstPass (c : Config p) : horizon c 1=c.tape.length := by
  rw [horizon,frontier,horizon,Nat.zero_add]
  rfl

theorem offset (c : Config p) (d : Nat) {i : Nat} (h : i≤c.tape.length) :
    i+horizon (iterateSource next c i) d≤horizon c (d+1) := by
  induction d with
  | zero => rw [horizon,firstPass,Nat.add_zero];exact h
  | succ d ih =>
    have a := frontierMono c ih
    rw [frontier,later,Nat.add_assoc] at a
    rw [horizon,horizon,frontier]
    exact a

theorem horizonMono (c : Config p) {i j : Nat} (h : i≤j) :
    horizon c i≤horizon c j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];exact Nat.le_refl _
    rw [horizon];exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

end Rule30.CTS
