import Rule30.CouplerStripeSelectBankVoteEastRouteEarlier

/-! At four times the source tick, everything strictly
east of the deciding pair has returned. Two doublings restore
both cells simultaneously for all possible settings of that pair. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Route
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Bridge (Point marker place pair localOr)

variable {x y : Row} {j s : Nat} {p q r : Point}

theorem reset (h : Seed x j) (g : Bridge.Ready x p) (v : Pass x j p q)
    (u : Above y x q) : Cycle y (Depth.slot q.slot+3) (p.tick*4) := by
  have a := pattern h g v 0
  rw [tick,show 4*0+1=1 by decide,Nat.mul_one] at a
  have f := prefixCycle h a
  have := Depth.nearSpot q.slot q.side
  unfold Above at u
  intro i l
  rw [u.after _ _ l,f _ (by unfold Depth.slot at l;omega),u i l]

theorem rewind (c : Cycle y (Depth.slot q.slot+3) (p.tick*4)) (t : Timed p r) :
    Shared (Depth.slot q.slot+1) (right y r.tick) (right y (p.tick*4)) := by
  obtain ⟨d,e⟩ := t
  have f := c.extend 2
  rw [show Depth.slot q.slot+3-↑(2:Nat)=Depth.slot q.slot+1 by omega,
    show (2:Nat)^2=4 by decide] at f
  rw [e,tick,Nat.mul_succ,←Nat.mul_assoc,Switch.Register.add]
  exact (f.times d).after _

theorem locked (h : Seed x j) (g : Bridge.Ready x p) (v : Pass x j p q)
    (u : Above y x q) (t : Timed p r) :
    localOr y r.tick p (pair p q)=localOr y q.tick p (pair p q) := by
  have c := reset h g v u
  have e : Shared (Depth.slot q.slot+1) (right y r.tick) (right y q.tick) :=
    fun i l => (rewind c t i l).trans (rewind c v.timed i l).symm
  have := (aligned v).2.2
  rw [localOr,localOr,e _ (by omega),e _ (by rw [show place p (pair p q+1)=
    place p (pair p q)-1 from Flow.nextSite _ _];omega)]

end Rule30.WriteChain.Select.Bank.Vote.East.Route
