import Rule30.CouplerStripeSelectBankVoteEastRouteRetry
import Rule30.CouplerStripeSelectBankVoteEastRouteAddress

/-! The selected event itself, including its time, changes
according to the physical OR. An inactive pair is passed over for
all future candidates on this link. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Route
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Bridge (Point marker place pair localOr)

variable {x y : Row} {j n : Nat} {p q r : Point}

theorem advance (h : Seed x j) (g : Bridge.Ready x p) (v : Next x j p q)
    (u : Above y x q) (f : Patch x y p.slot n) : ∃r,Next y j p r := by
  obtain ⟨r,e,a⟩ := seen h g v.toPass f
  have t : Timed p r := by unfold Timed;rw [e];exact v.timed
  have l := lower h g v.toPass u t a
  exact retry a (echo h g (Flow.outside f)) (Nat.lt_of_lt_of_le v.grows l) t

theorem active (h : Seed x j) (g : Bridge.Ready x p) (v : Next x j p q)
    (u : Above y x q) (f : Patch x y p.slot n)
    (e : localOr y q.tick p (pair p q)=true) :
    ∃r,Next y j p r ∧ r.tick=q.tick ∧ r.slot=q.slot := by
  obtain ⟨r,w,a⟩ := seen h g v.toPass f
  have t : Timed p r := by unfold Timed;rw [w];exact v.timed
  have l := (test h g v.toPass u t a).mpr e
  have b := Bridge.sameSchedule (above v.toPass u) j
  have z : Bridge.date y j p (pair p r+1)<r.tick := by
    rw [show pair p r=pair p q by unfold pair;rw [l],b.2 _ (Nat.le_refl _),w]
    exact v.reached
  exact ⟨r,⟨⟨a,t,by rw [l];exact v.grows,z⟩,fun _ m => w.symm ▸ notEarlier h g v u m⟩,w,l⟩

theorem selects (h : Seed x j) (g : Bridge.Ready x p) (v : Next x j p q)
    (u : Above y x q) (f : Patch x y p.slot n) (b : Next y j p r) :
    q.tick≤r.tick ∧
    (localOr y q.tick p (pair p q)=true → r.tick=q.tick ∧ r.slot=q.slot) ∧
    (localOr y q.tick p (pair p q)=false → q.slot<r.slot) := by
  refine ⟨notEarlier h g v u b.toPass,?_,?_⟩
  · intro e
    obtain ⟨i,m,w,l⟩ := active h g v u f e
    rw [sameNext b m]
    exact ⟨w,l⟩
  intro e
  have l := lower h g v.toPass u b.timed b.ready
  have z := test h g v.toPass u b.timed b.ready
  have r : r.slot≠q.slot := fun y => Bool.noConfusion (e.symm.trans (z.mp y))
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Route
