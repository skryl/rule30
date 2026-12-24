import Rule30.BobbinLogicTailPrimeEpochSwitchStripReadback
import Rule30.CouplerStripeRay

/-! A finite perturbation of one stationary alternating row. The last
defect follows its light ray. Coincident moving frames determine the
same past, and the inverse gate excludes a nontrivial return. -/
namespace Rule30.WriteChain.Halo
open Strip
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Center.Reverse (word)
open Coupler.Stripe (ray Gate Tail)

def Rim (x : Row) (r : Nat) : Prop :=
  x r≠stripe r ∧ Tail x stripe (↑r+1)

def Start (x : Row) (r : Nat) : Prop := Rim x r ∧ Gate x stripe 1

variable {x : Row} {r t s : Nat}

theorem Rim.future (h : Rim x r) (t : Nat) : Rim (run x t) (r+t) := by
  have a := (Stripe.advance (t:=t) alternating).mpr h.2
  refine ⟨?_,by simpa only [Int.natCast_add,Int.add_right_comm] using a⟩
  intro e
  apply h.1
  have b : Tail (run x t) stripe (↑r+↑t) := by
    intro i p
    by_cases l : i=↑r+↑t
    · rw [l,←Int.natCast_add,e]
    exact a _ (by omega)
  exact ((Stripe.advance alternating).mp b) _ (by omega)

theorem Rim.shifted (h : Rim x r) (t : Nat) (j : Int) (p : ↑r<j) :
    ray x t j=stripe (j+↑t) :=
  (h.future t).2 _ (by omega)

private theorem samePhase (h : Rim x r) (g : ray x s=ray x t) (j : Int) :
    stripe (j+↑s)=stripe (j+↑t) := by
  have b := congrFun g (↑r+1)
  rw [h.shifted _ _ (by omega),h.shifted _ _ (by omega),stripe,stripe] at b
  rw [Bool.eq_iff_iff] at b ⊢
  simp only [stripe,decide_eq_true_eq] at b ⊢
  omega

private theorem prior (h : Rim x r) (g : ray x (s+1)=ray x (t+1)) :
    ray x s=ray x t := by
  have e (i : Int) (l : ↑r<i) : ray x s i=ray x t i := by
    rw [h.shifted _ _ l,h.shifted _ _ l]
    have b := samePhase h g i
    rw [Bool.eq_iff_iff] at b ⊢
    simp only [stripe,decide_eq_true_eq] at b ⊢
    omega
  have p (n : Nat) : Tail (ray x s) (ray x t) (↑r+1-↑n) := by
    induction n with
    | zero => exact fun _ l => e _ (by omega)
    | succ n ih =>
      intro i l
      by_cases u : ↑r+1-↑n≤i
      · exact ih i u
      have a := congrFun g i
      rw [Stripe.onRay,Stripe.onRay,ih (i+1) (by omega),ih (i+2) (by omega)] at a
      simpa [localRule] using a
  exact funext fun i => p (↑r+1-i).toNat i (by omega)

private theorem earlier (h : Rim x r) (g : ray x s=ray x (t+s)) : x=ray x t := by
  induction s with
  | zero => simpa only [Nat.add_zero,Stripe.atZero] using g
  | succ s ih => exact ih (prior h g)

private theorem moveWord (x : Row) (t : Nat) (j : Int) (n : Nat) :
    word (ray x t) j n=word (run x t) (j+↑t) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [word,word,ih,show j+1+↑t=j+↑t+1 by omega]
    rfl

theorem Start.apart (h : Start x r) (g : ray x s=ray x t) : s=t := by
  suffices l : ∀a b : Nat, a<b → ray x a=ray x b → False by
    rcases Nat.lt_trichotomy s t with e|e|e
    · exact False.elim (l _ _ e g)
    · exact e
    exact False.elim (l _ _ e g.symm)
  intro a b l e
  let d := b-a
  have p : 0<d := by dsimp [d];omega
  have q := earlier (s:=a) (t:=d) h.1 (by rw [show d+a=b by dsimp [d];omega,e])
  have phase (i : Int) : stripe i=stripe (i+↑d) := by
    simpa only [Int.natCast_zero,Int.add_zero] using
      samePhase h.1 (s:=0) (t:=d) (by rw [Stripe.atZero];exact q) i
  have live : Gate (run x d) stripe (1+↑d) := by
    refine ⟨alternating,(phase 1).symm.trans h.2.2.1,?_,?_⟩
    · intro i f
      have k := h.2.2.2.1 (i-↑d) (by omega)
      rw [q,Stripe.ray,Stripe.offset,Int.sub_add_cancel,phase (i-↑d),Int.sub_add_cancel] at k
      exact k
    rw [←moveWord,←q]
    exact h.2.2.2.2
  have y := (Stripe.rewind live).first
  exact y.2 (h.2.first.1 _ (by omega))

end Rule30.WriteChain.Halo
