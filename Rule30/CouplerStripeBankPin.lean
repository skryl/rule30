import Rule30.CouplerStripeBankReuse

/-! The western edge of an incoming bit advances at full speed through a blank corridor. The following cell carries the OR of two source bits. No assumption is imposed on the eastern continuation. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Pin

def Plane (x : Row) (t : Nat) (c d : Bool) : Prop :=
  x 10=true ∧ (∀i : Int,10<i → i<10+2*↑t → x i=false) ∧
  x (10+2*↑t)=c ∧ x (11+2*↑t)=d

variable {x : Row} {t : Nat} {c d : Bool}

theorem blank (h : Plane x t c d) (j : Nat) (i : Int) (l : 10<i)
    (e : i+2*↑j<10+2*↑t) : ray x j i=false := by
  induction j generalizing i with
  | zero => rw [Stripe.atZero];exact h.2.1 _ l (by omega)
  | succ j ih =>
    rw [Stripe.onRay,ih _ l (by omega),ih _ (by omega) (by omega),ih _ (by omega) (by omega)]
    rfl

theorem front (h : Plane x t c d) (j : Nat) (i : Int) (l : 10<i)
    (e : i+2*↑j=10+2*↑t) : ray x j i=c := by
  induction j generalizing i with
  | zero => rw [Stripe.atZero,show i=10+2*↑t by omega];exact h.2.2.1
  | succ j ih =>
    rw [Stripe.onRay,blank h _ _ l (by omega),blank h _ _ (by omega) (by omega),
      ih _ (by omega) (by omega)]
    simp [localRule]

theorem trail (h : Plane x t c d) (j : Nat) (i : Int) (l : 10<i)
    (e : i+2*↑j=11+2*↑t) : (c || ray x j i)=(c || d) := by
  induction j generalizing i with
  | zero => rw [Stripe.atZero,show i=11+2*↑t by omega,h.2.2.2]
  | succ j ih =>
    rw [Stripe.onRay,blank h _ _ l (by omega),front h _ _ (by omega) (by omega),localRule,
      ih _ (by omega) (by omega)]
    cases c <;> cases d <;> rfl

theorem waiting (h : Plane x t c d) (j : Nat) (l : j<t) : ports x j=Dock.pair := by
  have r : ray x j 10=true := by
    induction j with
    | zero => rw [Stripe.atZero];exact h.1
    | succ j ih =>
      rw [Stripe.onRay,ih (by omega),blank h _ _ (by decide) (by omega),
        blank h _ _ (by decide) (by omega)]
      rfl
  exact Prod.ext r (blank h j 11 (by decide) (by omega))

theorem arrived (h : Plane x t c d) (l : 0<t) : ports x t=(!c,c || d) := by
  cases t with
  | zero => contradiction
  | succ t =>
    have u : ray x t 10=true := (Prod.mk.inj (waiting h t (by omega))).1
    rw [ports,Stripe.onRay,Stripe.onRay _ t 11,u,
      blank h _ _ (by decide) (by omega),blank h t 11 (by decide) (by omega),
      front h t (10+2) (by decide) (by omega),front h t (11+1) (by decide) (by omega)]
    simp only [localRule,trail h t (11+2) (by decide) (by omega)]
    cases c <;> cases d <;> rfl

end Pin

end Rule30.WriteChain.Bank
