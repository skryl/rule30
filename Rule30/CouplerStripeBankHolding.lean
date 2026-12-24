import Rule30.CouplerStripeBankFeed

/-! Two quiet rails protect everything west of the first ten sites. Each finite register of width w repeats exactly on all visits of stride 6 times 2^w, uniformly over its contents. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

/-- Compare against a single moving high and a blank eastern half-line. -/
def idle (y : Row) : Row := fun i => if i<10 then y i else decide (i=10)
def period (w : Nat) := 6*2^w
def visit (w q : Nat) := period w*q

theorem still (y : Row) (t : Nat) : Tail (ray (idle y) t) (idle y) 10 := by
  induction t with
  | zero => rw [Stripe.atZero];exact fun _ _ => rfl
  | succ t ih =>
    intro i l
    rw [Stripe.onRay,ih i l,ih _ (by omega),ih _ (by omega)]
    simp [idle,show ¬i<10 by omega,show ¬i+1<10 by omega,show ¬i+2<10 by omega,
      show i+1≠10 by omega,show i+2≠10 by omega,localRule]

theorem restore (y : Row) (w q : Nat) :
    Tail (ray (idle y) (visit w q)) (idle y) (10-↑w) := by
  have u : Tail (idle y) Stripe.blank (10-↑w+↑(w+1:Nat)) := by
    intro i l
    rw [idle,if_neg (by omega),decide_eq_false (by omega)]
    rfl
  rw [show visit w q=2^(w+1)*(3*q) by
    rw [visit,period,Nat.pow_succ]
    rw [show 6*2^w=2^w*2*3 by omega,Nat.mul_assoc (2^w*2)]]
  exact Stripe.finiteRay u _

variable {x : Row} {t : Nat}

theorem held (h : ∀j<t,ports x j=Dock.pair) (i : Int) (l : i<10) :
    ray x t i=ray (idle x) t i := by
  induction t generalizing i with
  | zero => rw [Stripe.atZero,Stripe.atZero,idle,if_pos l]
  | succ t ih =>
    have a := h t (by omega)
    have b (j : Int) (u : j≤11) : ray x t j=ray (idle x) t j := by
      by_cases v : j<10
      · exact ih (fun k e => h k (by omega)) j v
      rw [still x t j (by omega)]
      rcases show j=10 ∨ j=11 by omega with e|e
      · rw [e];exact (Prod.mk.inj a).1
      rw [e];exact (Prod.mk.inj a).2
    rw [Stripe.onRay,Stripe.onRay,b i (by omega),b (i+1) (by omega),b (i+2) (by omega)]

end Rule30.WriteChain.Bank
