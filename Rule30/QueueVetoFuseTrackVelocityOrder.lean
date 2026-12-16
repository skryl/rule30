import Rule30.QueueVetoFuseTrackVelocityCount

/-! The times need not be supplied by a schedule. Any strictly
increasing list of actual contacts has length at most twenty. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity.Hits
open Center.Masks (repeatBlock repeat_bit)
set_option maxRecDepth 8192
set_option Elab.async false

variable {x : Row} {r : Int} {n m : Nat}

theorem monotone (x : Row) (r : Int) (h : n≤m) :
    count x r n≤count x r m := by
  induction m with
  | zero => rw [show n=0 by omega];omega
  | succ m ih =>
    by_cases y : n=m+1
    · rw [y];omega
    have l := ih (by omega)
    rw [count]
    split <;> omega

theorem contacts (x : Row) (r : Int) (s : Nat → Nat) (n : Nat)
    (order : ∀ j,j+1<n → s j<s (j+1))
    (hit : ∀ j,j<n → touch (run x (s j)) (r+↑(s j))) :
    n≤20 := by
  have f (j : Nat) (u : j<n) : j+1≤count x r (s j) := by
    induction j with
    | zero =>
      have h := hit _ u
      cases e : s 0 with
      | zero =>
        rw [e,run,Int.natCast_zero,Int.add_zero] at h
        rw [count,if_pos h];omega
      | succ k =>
        rw [e] at h
        rw [count,if_pos h]
        omega
    | succ j ih =>
      have v := ih (by omega)
      have l := order j u
      have h := hit _ u
      obtain ⟨k,e⟩ : ∃ k,s (j+1)=k+1 := ⟨s (j+1)-1,by omega⟩
      have z := monotone x r (by omega : s j≤k)
      rw [e] at h ⊢
      rw [count,if_pos h]
      omega
  by_cases l : n=0
  · omega
  have u := f (n-1) (by omega)
  have v := twenty x r (s (n-1))
  omega

end Rule30.QueueVeto.FuseTrack.Velocity.Hits
