import Rule30.TrackQuorumTripleState
import Rule30.TrackQuorumTwoState
import Rule30.TrackQuorumDates

/-! A three-state detector for a single residue. Start two states
past reset. Internal probes are at times congruent to 2. Only the
final high, at a time congruent to 1, may signal success. -/
namespace Rule30.TrackQuorum.Gate
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def state (f : Nat → Bool) : Nat → Fin 3
  | 0 => 2
  | u+1 => Triple.step (state f u) (f u)

def fires (f : Nat → Bool) (u : Nat) := f u && decide ((state f u).val=0)

theorem watch (f : Nat → Bool) (t : Nat) (early : ∀u,u<t → f u=true → u%3=2) :
    ((state f t).val=(2+t)%3 ∧ ∀u,u<t → f u=false) ∨
    ((state f t).val=t%3 ∧ ∃u,u<t ∧ f u=true) := by
  induction t with
  | zero => exact .inl ⟨rfl,fun _ g => False.elim (by omega)⟩
  | succ t ih =>
    have v := ih (fun u l => early u (by omega))
    rw [state,Triple.step]
    cases h : f t
    · rw [if_neg (by decide : ¬false=true)]
      dsimp only
      rcases v with ⟨m,e⟩|⟨m,u,l,e⟩
      · refine .inl ⟨by omega,fun j k => ?_⟩
        by_cases y : j=t
        · rwa [y]
        exact e j (by omega)
      exact .inr ⟨by omega,u,by omega,e⟩
    have a := early t (by omega) h
    exact .inr ⟨by rw [if_pos rfl];change 0=_;omega,t,by omega,h⟩

theorem exclusive (f : Nat → Bool) (t : Nat)
    (early : ∀u,u<t → f u=true → u%3=2) (l : t%3=1)
    (late : ∀u,t<u → f u=false) (u : Nat) :
    fires f u=true ↔ u=t ∧ f t=true ∧ ∀v,v<t → f v=false := by
  rw [fires,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b⟩
    have g : u≤t := by
      by_cases k : t<u
      · rw [late u k] at a
        contradiction
      omega
    by_cases c : u=t
    · subst u
      rcases watch f t early with ⟨_,h⟩|⟨d,_⟩
      · exact ⟨rfl,a,h⟩
      omega
    have q := early u (by omega) a
    rcases watch f u (fun j k => early j (by omega)) with ⟨d,_⟩|⟨d,_⟩ <;> omega
  rintro ⟨rfl,a,b⟩
  rcases watch f u early with ⟨d,_⟩|⟨_,j,f,h⟩
  · exact ⟨a,by omega⟩
  rw [b _ f] at h
  contradiction

end Rule30.TrackQuorum.Gate
