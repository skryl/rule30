import Rule30.CouplerStripeSelectBankVoteEastRelayMode

/-! Every answer in the overlap is computed before the
new launch. The new chain reads the same sites before the next
launch again, with room for two further timing decisions. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Relay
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

variable {x : Row} {j k : Nat} {w : Span} {p q r : Point}

theorem first (v : Pass x j w p q) :
    Bridge.date x j p (last w p q)<Bridge.date x j p (last w p q+1) ∧
    Bridge.date x j p (last w p q+1)<q.tick :=
  ⟨Flow.increasing ..,v.prior⟩

theorem through (v : Pass x j w p q) (u : k≤offset w q+1) :
    Bridge.date x j p (gap p q+k)<q.tick := by
  have e : gap p q+k≤last w p q+1 := by unfold last;omega
  exact Nat.lt_of_le_of_lt (Bridge.monotone x j p e) v.prior

theorem time (v : Pass x j w p q) (l : k≤offset w q+1) :
    Bridge.date x j p (gap p q+k)<q.tick ∧ q.tick<Bridge.date x j q k :=
  ⟨through v l,Bridge.later ..⟩

theorem limit (v : Pass x j w q r) :
    offset w q+3≤last w q r+1 := by
  have l := v.grows
  have := forward w (Nat.le_of_lt l)
  unfold last gap
  omega

theorem more (v : Pass x j w q r) (l : k≤offset w q+3) :
    Bridge.date x j q k<r.tick :=
  Nat.lt_of_le_of_lt (Bridge.monotone x j q (Nat.le_trans l (limit v))) v.prior

theorem order (u : Pass x j w p q) (v : Pass x j w q r) (l : k≤offset w q+1) :
    place p (gap p q+k)=place q k ∧
    Bridge.date x j p (gap p q+k)<q.tick ∧
    q.tick<Bridge.date x j q k ∧ Bridge.date x j q (k+2)<r.tick :=
  ⟨sameSite u.grows _,through u l,Bridge.later ..,more v (by omega)⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Relay
