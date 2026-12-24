import Rule30.CouplerStripeSelectBankVoteEastRulerSuffixGuard

/-! The guard's date returns up to translation while
the cell being tested reverses. This applies at transfer zero
as well as every later transfer. -/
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

variable {x : Row} {j : Nat} {p : Point} {q : Nat → Point}

theorem flip (a : Levels x p q) (h : Seed x j) (k t i : Nat) :
    let r := q k
    let z := q (lift k i)
    let d := tap r z
    Bridge.date x j (send r (t+2^i)) d=z.tick+Bridge.date x j (send r t) d ∧
    signal x j q k (t+2^i) i=(!signal x j q k t i) := by
  let r := q k
  let z := q (lift k i)
  let d := tap r z
  have v : Visit x z.tick z.slot z.side := a.visits _
  have u : Shared (Bridge.marker z+1) (right x z.tick) x := prefixCycle h v
  have w : right x z.tick (Bridge.marker z)=(!x (Bridge.marker z)) := by
    rw [blank h _ (by have := Bridge.atMarker z;have := v.size;omega)]
    exact v.gap.mark
  have g : Bridge.marker z=place r d+1 := site _ _
    (a.far h (show k<lift k i by unfold lift;omega))
  have c : Bridge.marker z+1≤Flow.site (Depth.slot (send r t).slot) d+2 := by
    change Bridge.marker z+1≤place r d+2
    omega
  have f : Bridge.date x j (send r (t+2^i)) d=z.tick+Bridge.date x j (send r t) d := by
    rw [Ruler.date_shift,←show z.tick=(r.tick+r.tick)*2^i from halfTime a k i]
    exact congrArg _ (Flow.equalDate u _ _ _ c)
  refine ⟨f,?_⟩
  change right x (Bridge.date x j (send r (t+2^i)) d) (Bridge.marker z)=
    (!right x (Bridge.date x j (send r t) d) (Bridge.marker z))
  rw [f,Switch.Register.add]
  have b := Switch.Register.flip u (Bridge.date x j (send r t) d)
  rw [w] at b
  exact (show ∀a b c : Bool,(a ^^ b)=(!c ^^ c) → a=(!b) by decide) _ _ _ b

theorem codes (a : Levels x p q) (h : Seed x j) (k : Nat) :
    Counter (signal x j q k) ∧ Counter (control x j q k) := by
  have b : Changes (signal x j q k) := fun t i => (flip a h k t i).2
  refine ⟨counter b,counter ?_⟩
  intro t i
  rw [active a h,active a h,b]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
