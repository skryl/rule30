import Rule30.CouplerStripeSelectBankVoteEastRulerBlockPhase

/-! Every phase repeats its actual address and side on
all blocks. Its time is determined by H and its place in the block. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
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

def atBlock (p r : Point) (m : Nat) : Point := ⟨period p*m+r.tick,r.slot,r.side⟩

variable {x : Row} {j s e b i k l : Nat} {p r : Point} {q : Nat → Point}

theorem Phase.time (d : Phase x s e b r) (a : Base x s e p q) (m : Nat) :
    (atBlock p r m).tick=s*(count e*m+b) := by
  simp only [atBlock,a.length,d.date,Nat.mul_add,Nat.mul_assoc]

theorem cycle (a : Levels x p q) (h : Seed x j) :
    Cycle x (Bridge.marker (q 0)+1) (period p) := by
  have t : Visit x (q 0).tick (q 0).slot (q 0).side := a.visits _
  have v := prefixCycle h t
  rw [a.times,pulse,Nat.pow_zero,Nat.mul_one] at v
  exact v

theorem Phase.repeats (d : Phase x s e b r) (a : Base x s e p q)
    (h : Seed x j) (m : Nat) : Bridge.Ready x (atBlock p r m) := by
  have u : Visit x r.tick r.slot r.side := d.ready
  have f := d.before a h
  have g := a.grows
  have := Bridge.atMarker (q 0)
  have := Bridge.atMarker r
  have c := ((cycle a.toLevels h).times m).later r.tick
  have z : Bridge.marker (q 0)+1≤Depth.spot r.slot r.side := by
    change Bridge.marker (q 0)+1≤Bridge.marker r
    omega
  have t : Clock x (atBlock p r m).tick := by
    rw [d.time a m]
    exact multiple a.clock _ (by have := d.lower;omega)
  refine ⟨t,u.size,u.gap.size,(c _ z).trans u.gap.mark,?_,fun l => False.elim (by have := u.size;change r.slot=2 at l;omega)⟩
  intro i y w
  exact (c _ (by change Depth.spot r.slot r.side<i at y;omega)).trans (u.gap.clear _ y w)

theorem Phase.latest (d : Phase x s e b r) (a : Base x s e p q) (m : Nat) :
    (atBlock p r m).tick+s≤arrival p m := by
  have t := d.inside a
  change period p*m+r.tick+s≤period p*(m+1)
  rw [Nat.mul_succ]
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
