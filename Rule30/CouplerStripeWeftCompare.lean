import Rule30.CouplerStripeWeftCycle

/-! A raw high at the eastern edge announces the transition.
Every earlier visit starts the same program. The first signal changes
the pair supplied to the next execution. -/
namespace Rule30.WriteChain.Weft
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Dock (current turn shift slot)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {y : Row} {w d a b : Nat}

theorem Cycle.pulse (h : Cycle y w d) (a b : Nat) :
    Bank.Pulse (Bank.encode d a b y) (Bank.endAt d a b-1) (Bank.test a b,!Bank.test a b) := by
  rw [Bank.layout h.1,←Bank.order]
  exact Bank.fire _ _ _ _

theorem Cycle.date (h : Cycle y w d) (a b : Nat) (j : Nat) (l : j≤Bank.count a b) :
    Bank.visit d j<Bank.endAt d a b-1 := by
  have g := Nat.mul_le_mul_left (Bank.period d) l
  have u : 6≤Bank.period d := by
    unfold Bank.period
    have k : 2^2≤2^d := Nat.pow_le_pow_right (by decide) h.1
    omega
  unfold Bank.visit Bank.endAt
  rw [Bank.visit,Nat.mul_succ]
  omega

theorem same (d a b : Nat) (y : Row) :
    Bank.idle (Bank.encode d a b y)=Bank.idle y := by
  funext i
  rw [Bank.idle,Bank.idle,Bank.encode]
  split <;> rfl

theorem Cycle.hold (h : Cycle y w d) (a b : Nat) (j : Nat) (l : j≤Bank.count a b)
    (i : Int) (p : Bank.range w i) : ray (Bank.encode d a b y) (Bank.visit d j) i=y i := by
  rw [Bank.held (fun k t => (h.pulse a b).waiting k (Nat.lt_trans t (h.date a b j l))) i p.2,
    same,h.cell _ _ p]

theorem Cycle.changed (h : Cycle y w d) (a b : Nat) (i : Int) (p : Bank.range w i) :
    ray (Bank.encode d a b y) (Bank.endAt d a b) i=Bank.replaceAt y (Bank.test a b) i := by
  have g := (h.pulse a b).write i p.2
  have l := h.date a b 0 (Nat.zero_le _)
  dsimp only at g
  rw [show Bank.endAt d a b-1+1=Bank.endAt d a b by omega,same,
    Bank.replaceAt,Bank.endAt,h.cell _ _ p] at g
  unfold Bank.endAt Bank.replaceAt
  by_cases e : i=8
  · rw [h.cell _ 9 (by unfold Bank.range at *;omega)] at g
    exact g
  rwa [if_neg e] at g ⊢

end Rule30.WriteChain.Weft
