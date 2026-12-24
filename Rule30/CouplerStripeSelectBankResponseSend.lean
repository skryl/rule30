import Rule30.CouplerStripeSelectBankResponseSmall

/-! Every generated receiver's half-period is an exact
multiple of the lower sender's full period. Hence paired readouts
can use repetitions of the same earlier command. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Gate (Op)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap)

attribute [local irreducible] Carrier.ray Cascade.index Dispatch.build Dispatch.atLoad Dispatch.emits

variable {x : Row} {s j p t : Nat} {q : Bool}

theorem move (h : Live x s j p) (l : s+p<t) (f : Relay.Fire x j t q) :
    Relay.Fire x j (t+p) (!q) := by
  have a := aligned h (t:=t-1) (by omega)
  have y := Relay.marker (x:=x) (j:=j) (u:=t-1)
  rw [show t-1+1=t by omega] at y
  refine Relay.fire h.active (by omega) ?_ ?_
  · rw [show t+p=t-1+p+1 by omega,←Relay.marker,a,y]
    exact f.1.2.1
  rw [h.active.flips _ (by omega)]
  exact congrArg Bool.not f.1.1

theorem many (h : Live x s j p) (l : s+p<t) (f : Relay.Fire x j t q) (k : Nat) :
    Relay.Fire x j (t+(p+p)*k) q := by
  induction k with
  | zero => exact f
  | succ k ih =>
    have y := move h (by omega) (move h (by omega) ih)
    rw [Bool.not_not] at y
    rw [Nat.mul_succ,show t+((p+p)*k+(p+p))=t+(p+p)*k+p+p by omega]
    exact y

theorem send (xs : List Op) (n : Nat) (v : Word) (z : Bool)
    (m : Nat) (l : n<m) (u : Nat) (d : interval m ∣ u) :
    Relay.Fire (Dispatch.build xs n v z) (tap n) (Dispatch.emits xs n v 0 n+u)
      (Gate.follow xs z) := by
  have b : interval (n+1) ∣ interval m :=
    Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 l)
  obtain ⟨k,e⟩ := Nat.dvd_trans b d
  obtain ⟨a,c⟩ := launch xs n v z
  rw [e,Cascade.double]
  exact many (engine (Dispatch.initial xs n v z)) a c k

end Rule30.WriteChain.Select.Bank.Response
