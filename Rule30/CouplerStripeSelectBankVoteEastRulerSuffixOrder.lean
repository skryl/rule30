import Rule30.CouplerStripeSelectBankVoteEastRulerSuffixNextRead
import Rule30.CouplerStripeSelectBankVoteEastRulerSuffixDelivery

/-! For each higher line in the budget, the prior
answers, selected control, later answers and new address test
are strictly ordered. No two chains are stitched across rows. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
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
open Block (Base Setup Phase Operation period atBlock Tracks)

variable {x : Row} {j n s e b k t i d : Nat} {p r z : Point} {q : Nat → Point}

theorem separator (a : Base x s e p q) (h : Seed x j) (v : Phase x s e b r)
    (k t : Nat) :
    (send (q k) t).tick+s≤(atBlock p r (later k t)).tick := by
  have l : s≤r.tick := by
    rw [v.date]
    exact Nat.le_mul_of_pos_right _ v.lower
  have y : turn k t+1≤later k t := by
    have g : 1≤2^k := Nat.pow_pos (by decide)
    unfold later
    omega
  rw [(atTurn a.toLevels h k t).time]
  exact Nat.add_le_add (Nat.mul_le_mul_left (period p) y) l

structure Ordered (x : Row) (j s : Nat) (p : Point) (q : Nat → Point)
    (r : Point) (k t i : Nat) (z : Point) : Prop where
  incoming : Bridge.date x j (atBlock p r (turn k t)) (index r (q (lift k i))+2)<
    (send (q k) t).tick
  guard : Bridge.date x j (send (q k) t) (tap (q k) (q (lift k i))+1)<
    (send (q k) t).tick+s
  ordered : (send (q k) t).tick+s≤(atBlock p r (later k t)).tick
  outgoing : Bridge.date x j (atBlock p r (later k t)) (index r (q (lift k i))+2)<z.tick

theorem ordered (a : Setup x j n s e p q) (h : Seed x j) (v : Phase x s e b r)
    (w : Step x j p q k t d z) (l : lift k i<n) :
    Ordered x j s p q r k t i z := by
  have u := Block.reading a h v w.current
  have y := Block.reading a h v w.reply
  exact ⟨Nat.lt_of_lt_of_le (u.delivered _ (Nat.le_of_lt l)) u.finishes,
    ready a h l t,separator a.toBase h v k t,
    Nat.lt_of_lt_of_le (y.delivered _ (Nat.le_of_lt l)) y.finishes⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
