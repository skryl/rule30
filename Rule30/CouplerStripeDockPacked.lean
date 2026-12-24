import Rule30.CouplerStripeDockIdle

/-! Exact binary recurrence for the idle suffix. Shorter period
witnesses can replace the general power-of-two bound. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Center.Reverse (word short)
open Plan.Packed (update)

def represents (x : Row) (v : Nat) := ∀j : Nat,v.testBit j=x (-1+↑j)

def initial (r : Bits) (m : Nat) := word (idle r m) (-1) (pin m+3)

theorem represents_initial (r : Bits) (m : Nat) :
    represents (idle r m) (initial r m) := by
  intro j
  by_cases h : j<pin m+3
  · exact Center.word_bit _ _ h
  rw [initial,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))]
  exact ((vacant r m) _ (by omega)).symm

def ticks (v : Nat) : Nat → Nat
  | 0 => v
  | t+1 => update 1 (ticks v t)

theorem represents.later {x : Row} {v : Nat} (h : represents x v) (t : Nat) :
    represents (ray x t) (ticks v t) := by
  induction t with
  | zero => rw [Stripe.atZero,ticks];exact h
  | succ t ih =>
    intro j
    rw [ticks,Stripe.onRay]
    unfold represents at ih
    simp only [update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,ih,localRule]
    congr 3 <;> omega

theorem short_period {r : Bits} {m N : Nat} (a : 0<N)
    (h : ticks (initial r m) (2*N)=initial r m) : Period r m N := by
  have g := (represents_initial r m).later (2*N)
  rw [h] at g
  have e : Tail (ray (idle r m) (2*N)) (idle r m) (-1) := by
    intro i l
    have s := (g (i+1).toNat).symm.trans (represents_initial r m _)
    rwa [show -1+↑(i+1).toNat=i by omega] at s
  refine ⟨a,?_⟩
  rw [show 6*N=2*N+(2*N+2*N) by omega,Stripe.rayAdd]
  have d : Tail (ray (idle r m) (2*N+2*N)) (idle r m) (-1) := by
    rw [Stripe.rayAdd]
    exact fun i l => (Stripe.rayTail e _ i l).trans (e _ l)
  exact fun i l => (Stripe.rayTail e _ i l).trans (d _ l)

end Rule30.WriteChain.Dock
