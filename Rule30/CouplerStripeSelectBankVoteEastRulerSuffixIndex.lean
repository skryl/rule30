import Rule30.CouplerStripeSelectBankVoteEastRulerSuffixClock

/-! Every higher digit occurs at a guard site of the
selected chain. When the next marker addresses the same slot,
this is the very first guard. -/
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

def tap (r z : Point) := (Depth.slot r.slot+1-Bridge.marker z).toNat

theorem site (r z : Point) (e : Bridge.marker z<Bridge.marker r) :
    Bridge.marker z=place r (tap r z)+1 := by
  have := Bridge.atMarker r
  rw [Bridge.level,tap,Depth.slot]
  omega

theorem entry (r z : Point) (e : Bridge.marker z<Bridge.marker r) :
    tap r z=0 ↔ r.slot=z.slot := by
  have := Bridge.atMarker r
  have := Bridge.atMarker z
  unfold tap Depth.slot
  omega

theorem ordinary (r z : Point) (l : r.slot<z.slot) : tap r z=index r z+1 := by
  have := Bridge.atMarker z
  unfold tap index Depth.slot
  omega

theorem bound (r z : Point) : tap r z≤index r z+1 := by
  unfold tap index
  omega

variable {x : Row} {j k i n : Nat} {p : Point} {q : Nat → Point}

theorem forward (a : Levels x p q) (h : Seed x j) (l : lift k i<n) :
    (q k).slot<(q n).slot := by
  have := a.far h (show k<lift k i by unfold lift;omega)
  have := a.far h l
  have := Bridge.atMarker (q k)
  have := Bridge.atMarker (q n)
  omega

theorem halfTime (a : Levels x p q) (k i : Nat) :
    (q (lift k i)).tick=((q k).tick+(q k).tick)*2^i := by
  rw [a.times,lift,pulse,Nat.pow_add 2 (k+1) i,←Nat.mul_assoc]
  rw [a.times,pulse,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
