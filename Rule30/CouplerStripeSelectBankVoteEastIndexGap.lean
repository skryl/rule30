import Rule30.CouplerStripeSelectBankVoteEastIndexTarget

/-! At the first candidate time 4S the interval strictly
east of the sender has returned on every trial. The first high
in the delivered interval locates the whole subsequent scan. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Index
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required

variable {x y : Row} {j k : Nat} {p : Point}

theorem clear (h : Seed x j) (a : Bridge.Ready x p)
    (u : Shared (Depth.slot p.slot+1) y x) :
    ∀r : Int,place p 0<r → r<0 → right y (p.tick*4) r=false := by
  obtain ⟨d,b,f,l⟩ := Route.base h a
  intro r v e
  have z := Depth.nearSpot d b
  have w := Bridge.level p 0
  exact (u.after _ _ (by unfold Depth.slot;omega)).trans (f.gap.clear _ (by omega) e)

theorem clock (a : Bridge.Ready x p) (u : Shared (Depth.slot p.slot+1) y x) :
    Clock y (p.tick*4) := by
  have g : Visit x p.tick p.slot p.side := a
  exact Route.clock (Route.east a u) (multiple g.tick 4 (by decide))

theorem location (p : Point) {r : Int} (e : place p k<r) (l : r≤place p 0) :
    ∃i,i<k ∧ place p i=r := by
  rw [Bridge.level] at e l
  refine ⟨(-2*↑p.slot-1-r).toNat,by omega,?_⟩
  rw [Bridge.level]
  omega

theorem scan (h : Seed x j) (a : Bridge.Ready x p)
    (u : Shared (Depth.slot p.slot+1) y x)
    (w : ∀i : Nat,i<k → right y (p.tick*4) (place p i)=false)
    (g : right y (p.tick*4) (place p k)=true) :
    Bridge.Ready y (target p k) := by
  have v : Visit x p.tick p.slot p.side := a
  have := v.size
  have := grows p k
  have e : Depth.spot (target p k).slot (target p k).side=place p k := marker p k
  refine ⟨clock a u,by omega,by omega,?_,?_,fun l => False.elim (by omega)⟩
  · rw [e]
    exact g
  intro r l q
  by_cases b : place p 0<r
  · exact clear h a u _ b q
  obtain ⟨i,d,c⟩ := location p (k:=k) (r:=r) (by omega) (by omega)
  rw [←c]
  exact w i d

end Rule30.WriteChain.Select.Bank.Vote.East.Index
