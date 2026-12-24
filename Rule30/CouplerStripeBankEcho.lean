import Rule30.CouplerStripeBankOrder

/-! Every finite controlled word repeats on one trajectory, including the two comparison outputs, the quiet interval and the first pulse after each return. The period is a bound, not a schedule used by the cells. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def extent (w a b : Nat) := Dock.edge 0 (2^w*max (a+1) (b+1)+2)
def cycle (w a b : Nat) := 2^(extent w a b+w)

theorem long (w a b : Nat) : 0<cycle w a b := Nat.two_pow_pos _

theorem again (w a b : Nat) (y : Row) (n t : Nat) (i : Int) (l : 10-↑w≤i) :
    ray (setup w a b y) (cycle w a b*n+t) i=ray (setup w a b y) t i := by
  have e : Tail (setup w a b y) Stripe.blank (-↑w+↑(extent w a b+w:Nat)) := by
    rw [show -(↑w:Int)+↑(extent w a b+w:Nat)=↑(extent w a b) by omega]
    exact ends _ _ _ _
  rw [Stripe.rayAdd]
  exact Stripe.rayTail (Stripe.finiteRay e n) t i (by omega)

theorem restart (w a b : Nat) (y : Row) (n : Nat) :
    Pulse (ray (setup w a b y) (cycle w a b*n)) (alarm w a b) (Duplex.order a b) := by
  have e (t : Nat) :
      ports (ray (setup w a b y) (cycle w a b*n)) t=ports (setup w a b y) t := by
    rw [ports,ports,←Stripe.rayAdd,again _ _ _ _ _ _ 10 (by omega),again _ _ _ _ _ _ 11 (by omega)]
  have h := fire w a b y
  exact ⟨fun j l => (e j).trans (h.waiting j l),(e _).trans h.fire,(e _).trans h.read⟩

theorem unbounded (w a b L : Nat) :
    ∃n, L<cycle w a b*n := by
  refine ⟨L+1,?_⟩
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (long w a b))

end Rule30.WriteChain.Bank
