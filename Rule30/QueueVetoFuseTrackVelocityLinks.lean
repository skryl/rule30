import Rule30.QueueVetoFuseTrackVelocityVisits

namespace Rule30.QueueVeto.FuseTrack.Velocity.Hits
open Center.Masks (repeatBlock repeat_bit)
set_option maxRecDepth 8192
set_option Elab.async false

private theorem selected {a n : Nat} (h : sweep a n=true) (j : Nat) (u : j<n)
    (l : a+j<size) : check (a+j)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sweep,Bool.and_eq_true] at h
    by_cases e : j=n
    · rw [e] at l ⊢
      rw [decide_eq_false (by omega : ¬ a+n≥size),Bool.false_or] at h
      exact h.1
    exact ih h.2 (by omega)

private theorem verified {i : Nat} (l : i<size) : check i=true := by
  have eq : i/128*128+i%128=i := by omega
  unfold size at l
  have h := selected (certified (i/128) (by omega)) (i%128) (by omega) (by unfold size; omega)
  rw [eq] at h
  exact h


theorem allLinks {i : Nat} (l : i<size) :
    Safe (meter i) ∧ ∀ k : Nat,k<4 →
      let j := (node i).link k
      Follows (meter i) (meter j) (shift (node i) (node j)) := by
  have h := verified l
  simp only [check,Bool.and_eq_true] at h
  refine ⟨safe h.1.1.1.1,?_⟩
  intro k u
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
  · exact follows h.1.1.1.2
  · exact follows h.1.1.2
  · exact follows h.1.2
  exact follows h.2

end Rule30.QueueVeto.FuseTrack.Velocity.Hits
