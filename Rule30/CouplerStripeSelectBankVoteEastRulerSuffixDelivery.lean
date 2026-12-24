import Rule30.CouplerStripeSelectBankVoteEastRulerSuffixGuard

/-! Every represented control decision finishes before
the next H clock, including the first transfer when two successive
marker depths use a single payload. -/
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

variable {x : Row} {j n s e k t i : Nat} {p : Point} {q : Nat → Point}

theorem ready (a : Setup x j n s e p q) (h : Seed x j) (l : lift k i<n) (t : Nat) :
    Bridge.date x j (send (q k) t) (tap (q k) (q (lift k i))+1)<
      (send (q k) t).tick+s := by
  have v := a.issued h
    (show (send (q k) t).slot<(q n).slot from forward a.toLevels h l) (Nat.le_of_lt l)
  have r : index (send (q k) t) (q (lift k i))=index (q k) (q (lift k i)) := rfl
  rw [r] at v
  have := bound (q k) (q (lift k i))
  exact Nat.lt_of_le_of_lt (Bridge.monotone x j _ (by omega)) v

theorem controlled (x : Row) (j : Nat) (q : Nat → Point) (k t i : Nat) :
    let r := send (q k) t
    let d := tap (q k) (q (lift k i))
    control x j q k t i=true ↔ Bridge.date x j r (d+1)=Bridge.date x j r d+1 := by
  dsimp only
  rw [control,openAt,decide_eq_true_iff,pauseAt,Bridge.date,Bridge.date,Flow.nextDate,Flow.endAt]
  omega

theorem source (a : Levels x p q) (h : Seed x j) (k t i : Nat) :
    let r := send (q k) t
    let d := tap (q k) (q (lift k i))
    Bridge.output x j r (d+1)=(Flow.operand x j (Depth.slot r.slot)
      (Bridge.first r) d ^^ Bridge.output x j r d) :=
  (Bridge.chain h (sent h (a.visits k) t)).handoff _

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
