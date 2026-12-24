import Rule30.CouplerStripeSelectBankResponseLocal

/-! The change stream cannot be constant for a full
half-period and its closing bit. Otherwise the tap would return
every four ticks and fail to complement. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
attribute [local irreducible] Carrier.ray

variable {x : Row} {s j t p : Nat}

theorem restores (h : Live x s j p) (l : s≤t)
    (a : ∀u,t≤u → u<t+4 → changed x j p u=changed x j p (u+1)) :
    ray x (t+4) j=ray x t j := by
  have f := pair h l (a t (by omega) (by omega)) (a (t+1) (by omega) (by omega))
  have g := pair h (t:=t+2) (by omega) (a (t+2) (by omega) (by omega))
    (a (t+3) (by omega) (by omega))
  rw [f,a t (by omega) (by omega),a (t+1) (by omega) (by omega),
    Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at g
  exact g

theorem varies (h : Live x s j p) (l : s≤t) :
    ∃u,t≤u ∧ u<t+p ∧ changed x j p u≠changed x j p (u+1) := by
  apply Classical.byContradiction
  intro bad
  have e (u : Nat) (a : t≤u) (b : u<t+p) : changed x j p u=changed x j p (u+1) :=
    Classical.byContradiction (fun d => bad ⟨u,a,b,d⟩)
  have z (k : Nat) (a : 4*k≤p) : ray x (t+4*k) j=ray x t j := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,restores h (by omega)
        (fun _ _ _ => e _ (by omega) (by omega)),ih (by omega)]
  have b := h.multiple
  have f := z (p/4) (by omega)
  rw [show 4*(p/4)=p by omega,h.active.flips _ l] at f
  exact (show ∀r : Bool,(!r)≠r by decide) _ f

end Rule30.WriteChain.Select.Bank.Response
