import Rule30.QueueVetoFuseTrackVelocityBook

namespace Rule30.QueueVeto.FuseTrack.Velocity
open Rotor.Front.Pair.Compass.Queue.Flare
open Splice (pack left right)
set_option maxRecDepth 8192
set_option Elab.async false

private theorem selected {a n : Nat} (h : sweep a n=true) (j : Nat) (u : j<n)
    (l : a+j<size) : test (a+j)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sweep,Bool.and_eq_true] at h
    by_cases e : j=n
    · rw [e] at l ⊢
      rw [decide_eq_false (by omega : ¬ a+n≥size),Bool.false_or] at h
      exact h.1
    exact ih h.2 (by omega)

private theorem verified {i : Nat} (l : i<size) : test i=true := by
  have eq : i/128*128+i%128=i := by omega
  unfold size at l
  have h := selected (certified (i/128) (by omega)) (i%128) (by omega) (by unfold size; omega)
  rw [eq] at h
  exact h

private theorem ok {y : Record} {j : Nat} (h : check y j=true) :
    y.link j<size ∧ Legal y (node (y.link j)) j := by
  by_cases e : y.cost<4096 <;>
    simpa only [check,legalB,Legal,allowB,Allow,e,if_true,if_false,Bool.and_eq_true,
      Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using h

theorem closed {i : Nat} (l : i<size) :
    Valid (node i) ∧ upper (node i)=boundary (i+1) ∧
    ∀ j : Nat,j<4 → (node i).link j<size ∧ Legal (node i) (node ((node i).link j)) j := by
  have h := verified l
  simp only [test,rowB,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    bne_iff_ne,beq_iff_eq] at h
  refine ⟨?_,h.1.1.1.1.2,?_⟩
  · simpa only [Valid,and_assoc] using h.1.1.1.1.1
  intro j u
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · exact ok h.1.1.1.2
  · exact ok h.1.1.2
  · exact ok h.1.2
  exact ok h.2


end Rule30.QueueVeto.FuseTrack.Velocity
