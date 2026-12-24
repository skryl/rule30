import Rule30.CouplerStripeWeftRegister

/-! The comparison addresses use one shared stride. A return
of the idle suffix certifies a shorter stride than the general bound. -/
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

def Cycle (y : Row) (w d : Nat) :=
  2≤d ∧ Tail (ray (Bank.idle y) (Bank.period d)) (Bank.idle y) (10-↑w)

variable {x y : Row} {w d : Nat}

theorem uniform (y : Row) (p : 2≤w) : Cycle y w w := by
  refine ⟨p,?_⟩
  have h := Bank.restore y w 1
  rwa [Bank.visit,Nat.mul_one] at h

theorem Cycle.visits (h : Cycle y w d) (j : Nat) :
    Tail (ray (Bank.idle y) (Bank.visit d j)) (Bank.idle y) (10-↑w) := by
  induction j with
  | zero => rw [Bank.visit,Nat.mul_zero,Stripe.atZero];exact fun _ _ => rfl
  | succ j ih =>
    rw [Bank.visit,Nat.mul_succ,Stripe.rayAdd]
    intro i l
    exact (Stripe.rayTail ih (Bank.period d) i l).trans (h.2 i l)

theorem Cycle.cell (h : Cycle y w d) (j : Nat) (i : Int) (l : Bank.range w i) :
    ray (Bank.idle y) (Bank.visit d j) i=y i := by
  rw [h.visits j i l.1,Bank.idle,if_pos l.2]

def literal (y : Row) (w : Nat) :=
  Center.Reverse.word (Bank.idle y) (10-↑w) (w+1)

theorem literal_rep (y : Row) (w : Nat) :
    Dock.represents (offset (Bank.idle y) (11-↑w)) (literal y w) := by
  intro j
  rw [offset,show -1+↑j+(11-↑w)=10-↑w+↑j by omega,literal]
  by_cases l : j<w+1
  · exact Center.word_bit _ _ l
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [Bank.idle,if_neg (by omega),decide_eq_false (by omega)]

theorem compact (p : 2≤d) (h : Dock.ticks (literal y w) (2*2^d)=literal y w) :
    Cycle y w d := by
  have e := (literal_rep y w).later (2*2^d)
  rw [h] at e
  have r : Tail (ray (Bank.idle y) (2*2^d)) (Bank.idle y) (10-↑w) := by
    intro i l
    have u := (e (i-10+↑w).toNat).symm.trans (literal_rep y w _)
    rw [ray,Stripe.offsetRun,offset,offset,offset,
      show -1+↑(i-10+↑w).toNat+↑(2*2^d:Nat)+(11-↑w)=i+↑(2*2^d:Nat) by omega,
      show -1+↑(i-10+↑w).toNat+(11-↑w)=i by omega] at u
    exact u
  refine ⟨p,?_⟩
  rw [Bank.period,show 6*2^d=2*2^d+(2*2^d+2*2^d) by omega,Stripe.rayAdd]
  have k : Tail (ray (Bank.idle y) (2*2^d+2*2^d)) (Bank.idle y) (10-↑w) := by
    rw [Stripe.rayAdd]
    exact fun i l => (Stripe.rayTail r _ i l).trans (r _ l)
  exact fun i l => (Stripe.rayTail r _ i l).trans (k _ l)

end Rule30.WriteChain.Weft
