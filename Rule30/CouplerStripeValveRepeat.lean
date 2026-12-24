import Rule30.CouplerStripeValveStream
import Rule30.CouplerStripeDyadic

/-! The eastern rays return exactly. This repeats the entire
intervening trace including all unscheduled ticks. Meanwhile the
western spacing changes continue at unbounded depth. -/
namespace Rule30.WriteChain.Valve
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Bridge
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Coupler.Stripe (ray Tail)

def cycle (n a : Nat) := 2^(Forge.endAt n a 1+1)*2

theorem returns (n a : Nat) (v : Mode) (d q : Bool) (m t : Nat) :
    let x := device n a v d q
    Tail (ray x (cycle n a*m+t)) (ray x t) 0 := by
  let x := device n a v d q
  have s := Stripe.tailBeat alternating (start n a v d q).1.2
  have g : Tail (ray x (cycle n a)) x 0 := by
    have p := Stripe.stretched s (Forge.endAt n a 1+1)
    rw [show (↑(Forge.endAt n a 1):Int)+1-↑(Forge.endAt n a 1+1:Nat)=0 by omega] at p
    exact p
  have e : Tail (ray x (cycle n a*m)) x 0 := by
    induction m with
    | zero => rw [Nat.mul_zero,Stripe.atZero];exact fun _ _ => rfl
    | succ m ih =>
      rw [Nat.mul_succ,Stripe.rayAdd]
      exact fun i l => (Stripe.rayTail ih _ i l).trans (g _ l)
  dsimp only
  rw [Stripe.rayAdd]
  exact Stripe.rayTail e _

theorem inside {n k : Nat} (a : Nat) (l : k<width n) :
    date n a k+2<cycle n a := by
  have p := embedded l
  have g := bounds n
  have z := geometry k
  have s := Forge.size n a 1
  have b : date n a k+2<Forge.endAt n a 1+1 := by
    unfold date age Forge.endAt Forge.center origin Forge.delay
    omega
  have w := Nat.lt_two_pow_self (n:=Forge.endAt n a 1+1)
  unfold cycle
  omega

theorem repeated {n a : Nat} {v : Mode} {d q : Bool} {t : Nat} {p : Bool}
    (h : gateAt (device n a v d q) v t q p) (m : Nat) :
    gateAt (device n a v d q) v (cycle n a*m+t) q p := by
  have c := returns n a v d q m t
  exact Valve.update
    ((c _ (by unfold guard target;omega)).trans h.1)
    ((c _ (by unfold source target;omega)).trans h.2.1)

theorem Stream.forever {n a : Nat} {v : Mode} {f : Nat → Bool} (h : Stream n a v f)
    (r : Nat) (l : r<count v n) :
    ∃t,t+2<cycle n a ∧ ∀d q m,
      gateAt (device n a v d q) v (cycle n a*m+t) q (f r) := by
  obtain ⟨j,u,_,_,g⟩ := h.hit r l
  exact ⟨date n a (3+j),inside a (by unfold width;omega),fun d q m => repeated (g d q) m⟩

end Rule30.WriteChain.Valve
