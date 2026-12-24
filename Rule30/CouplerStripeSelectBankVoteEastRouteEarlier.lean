import Rule30.CouplerStripeSelectBankVoteEastRouteFamily
import Rule30.CouplerStripeSelectBankVoteEastRouteKeep

/-! With only the final pair and deeper data changed, no
trial can select an earlier clock. Its marker is at least as deep
in every member of the tested family. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Route
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Bridge (Point marker place pair localOr)

variable {x y : Row} {j : Nat} {p q r : Point}

def Above (y x : Row) (q : Point) := Shared (Depth.slot q.slot+3) y x

theorem above (v : Pass x j p q) (u : Above y x q) :
    Shared (place p (pair p q)+1) y x :=
  fun i e => u i (by have := (aligned v).2.2;omega)

theorem holds (v : Pass x j p q) (u : Above y x q) :
    Shared (Depth.slot p.slot+1) y x :=
  fun i e => u i (by have := v.grows;unfold Depth.slot at *;omega)

theorem sameTick (h : Seed x j) (g : Bridge.Ready x p) (v : Pass x j p q)
    (t : Timed p r) : Visit x r.tick q.slot q.side := by
  obtain ⟨d,e⟩ := t
  rw [e]
  exact pattern h g v _

theorem lower (h : Seed x j) (g : Bridge.Ready x p) (v : Pass x j p q)
    (u : Above y x q) (t : Timed p r) (a : Bridge.Ready y r) :
    q.slot≤r.slot := by
  have f := sameTick h g v t
  change Visit y r.tick r.slot r.side at a
  by_cases b : q.slot≤r.slot
  · exact b
  have e := a.gap.mark
  have := Depth.nearSpot q.slot q.side
  have := Depth.nearSpot r.slot r.side
  have := a.size
  unfold Above at u
  rw [u.after r.tick _ (by unfold Depth.slot;omega),
    f.gap.clear _ (by omega) (by omega)] at e
  contradiction

theorem notEarlier (h : Seed x j) (g : Bridge.Ready x p) (v : Next x j p q)
    (u : Above y x q) (b : Pass y j p r) : q.tick≤r.tick := by
  have l := lower h g v.toPass u b.timed b.ready
  have a := sameTick h g v.toPass b.timed
  have z := Bridge.sameSchedule (above v.toPass u) j
  have e : Bridge.date x j p (pair p q+1)<r.tick := by
    rw [←z.2 _ (Nat.le_refl _)]
    exact Nat.lt_of_le_of_lt (Bridge.monotone y j p (by unfold pair;omega)) b.reached
  exact v.first ⟨r.tick,q.slot,q.side⟩ ⟨a,b.timed,v.grows,e⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Route
