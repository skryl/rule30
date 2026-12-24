import Rule30.CouplerStripeBankPinWrite

/-! A two-bit receiver can reuse either literal bit after any positive even delay. A sufficiently long delay works simultaneously for every bit of an arbitrarily wide word. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Pin

theorem toggle (x : Row) (t : Nat) :
    ray (idle x) (t+1) 8= !ray (idle x) t 8 ∧
    ray (idle x) (t+1) 9= !ray (idle x) t 9 := by
  have h : ray (idle x) t 10=true := still _ _ _ (by decide)
  rw [Stripe.onRay,Stripe.onRay _ _ 9,show (8:Int)+2=10 by decide,show (9:Int)+1=10 by decide,h]
  simp [localRule]

theorem even (x : Row) (n : Nat) :
    ray (idle x) (2*n) 8=x 8 ∧ ray (idle x) (2*n) 9=x 9 := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,Stripe.atZero]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,(toggle _ _).1,(toggle _ _).2,
       (toggle _ _).1,(toggle _ _).2,Bool.not_not,Bool.not_not]
    exact ih

theorem pair (x : Row) (n : Nat) : Aligned x (2*n+1) 2 := by
  intro i l
  rw [show 2*n+1+1=2*(n+1) by omega]
  rcases show i=8 ∨ i=9 by unfold range at l;omega with h|h
  · rw [h];exact (even x _).1
  rw [h];exact (even x _).2

theorem wide (x : Row) (w n : Nat) : Aligned x (visit w (n+1)-1) w := by
  intro i l
  have u : 0<visit w (n+1) := Nat.mul_pos (positive w) (Nat.succ_pos n)
  rw [Nat.sub_add_cancel u]
  exact returnCell x _ _ _ l

end Pin

end Rule30.WriteChain.Bank
