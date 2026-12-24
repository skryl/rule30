import Rule30.BobbinLogicTailPrimeEpochSwitchScan

/-! No information returns to lower cell indices. Every prefix remains
distinguishable, both in the sweep representation and after conversion
to the simultaneous representation. -/

namespace Rule30.WriteChain.Scan

set_option maxHeartbeats 4000000

def Agree (n : Nat) (w v : Word) := ∀i, i<n → w i=v i

variable {w v : Word} {m n : Nat}

theorem Agree.flow_eq (h : Agree n w v) (u : Port) (i : Nat) (l : i≤n) :
    flow u w i=flow u v i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [flow,flow,ih (by omega),h i (by omega)]

theorem Agree.sweep_eq (h : Agree n w v) (u : Port) :
    Agree n (sweep u w) (sweep u v) := by
  intro i hi
  rw [sweep,sweep,h.flow_eq _ _ (by omega),h i hi]

theorem Agree.undo_eq (h : Agree n w v) (u : Port) :
    Agree n (undo u w) (undo u v) := by
  intro i hi
  cases i with
  | zero => rw [undo,undo,h _ hi]
  | succ i => rw [undo,undo,h i (by omega),h _ hi]

theorem sweep_exact (u : Port) : Agree n (sweep u w) (sweep u v) ↔ Agree n w v := by
  refine ⟨fun h => ?_,fun h => h.sweep_eq _⟩
  have e := h.undo_eq u
  rwa [backwards,backwards] at e

theorem undo_exact (u : Port) : Agree n (undo u w) (undo u v) ↔ Agree n w v := by
  refine ⟨fun h => ?_,fun h => h.undo_eq _⟩
  have e := h.sweep_eq u
  rwa [onto,onto] at e

theorem no_return (p : Nat → Port) (t : Nat) :
    Agree n (evolve p w t) (evolve p v t) ↔ Agree n w v := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve,evolve,sweep_exact,ih]

/-- Undo with an arbitrary dummy inlet. After k steps it has no effect
at indices i ≥ k. -/
def back (w : Word) : Nat → Word
  | 0 => w
  | k+1 => undo (false,false) (back w k)

theorem back_exact (k : Nat) : Agree n (back w k) (back v k) ↔ Agree n w v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [back,back,undo_exact,ih]

def simultaneous (w : Word) : Word := fun i => back w i i

theorem same_width : Agree n (simultaneous w) (simultaneous v) ↔ Agree n w v := by
  refine ⟨?_,fun h i l => ((back_exact i).mpr h) _ l⟩
  induction n with
  | zero => exact fun _ _ l => False.elim (by omega)
  | succ n ih =>
    intro h
    have g := ih (fun i hi => h i (by omega))
    apply (back_exact n).mp
    intro i hi
    by_cases e : i=n
    · subst i
      exact h n hi
    exact (back_exact n).mpr g _ (by omega)

end Rule30.WriteChain.Scan
