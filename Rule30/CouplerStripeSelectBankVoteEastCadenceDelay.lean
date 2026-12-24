import Rule30.CouplerStripeSelectBankVoteEastCadenceHistory
import Rule30.CouplerStripeSelectBankVoteEastCadenceCost

/-! A beacon bounds each search by the current distance.
Consequently every answer through the requested depth and its
next timing decision are ready before the next launch. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Cadence
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

variable {x y : Row} {j s r m n i d : Nat} {p q : Point}

theorem distance (y : Row) (j : Nat) (p : Point) (i : Nat) :
    Flow.pause y j (Depth.slot p.slot) (Bridge.first p) i≤j+2*p.slot+i := by
  unfold Flow.pause Flow.wait
  apply Nat.le_trans (Flow.searchBound ..)
  unfold Flow.site Depth.slot
  omega

theorem lag (y : Row) (j : Nat) (p : Point) (a : j+2*p.slot+i≤d) :
    Bridge.date y j p i≤Bridge.first p+i*d := by
  induction i with
  | zero => rw [Nat.zero_mul,Nat.add_zero];exact Nat.le_refl _
  | succ i ih =>
    have v := ih (by omega)
    have u := distance y j p i
    rw [Bridge.date,Flow.nextDate,Flow.endAt,Nat.succ_mul]
    unfold Bridge.date at v
    omega

theorem due (h : Seed x j) (a : Pick x s r p) (l : j+2*p.slot+i≤d)
    (v : d^2≤tick s r) (y : Row) : Bridge.date y j p i<3*p.tick := by
  have c := budget h (show Visit x p.tick p.slot p.side from a.ready)
  have f := Strip.sourceTime p
  have u := lag y j p l
  have z := Nat.mul_le_mul_right d (show i≤d by omega)
  rw [Nat.pow_two,←a.time] at v
  omega

theorem budgeted (h : Seed x j) (c : Clock x s)
    (a : Pick x s r p) (b : Pick x s m q) (l : r≤m) (v : Room s j r m n)
    (y : Row) (e : i≤2*n+5) :
    Bridge.date y j p (Relay.gap p q+i)<3*p.tick := by
  have g := order h c a b l
  have z := size h c b
  apply due h a _ v
  unfold Relay.gap radius
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
