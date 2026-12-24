import Rule30.CouplerStripeSelectBankVoteEastRouteLock

/-! Every tested row has an actual scan at the unedited
receiver tick. On this scan and all later candidates, the same
OR chooses the original slot or a strictly deeper one. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Route
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Bridge (Point marker place pair localOr)

variable {x y : Row} {j n : Nat} {p q r : Point}

theorem seen (h : Seed x j) (g : Bridge.Ready x p) (v : Pass x j p q)
    (f : Patch x y p.slot n) : ∃r,r.tick=q.tick ∧ Bridge.Ready y r := by
  have u := east g (Flow.outside f)
  have a : Visit x q.tick q.slot q.side := v.ready
  have c := clock u a.tick
  obtain ⟨k,b,l,w⟩ := Pivot.deep (patchEdge h f)
    ((u _ (by decide)).trans (edge h).1) c.1
    (fun i l e => (c.2.2 i l).trans ((u i l).trans (blank h _ e)))
  exact ⟨⟨q.tick,k,b⟩,rfl,c,l,w⟩

theorem trigger (v : Pass x j p q) (w : Bridge.Ready y r) (l : q.slot≤r.slot) :
    r.slot=q.slot ↔ localOr y r.tick p (pair p q)=true := by
  change Visit y r.tick r.slot r.side at w
  have f := w.gap
  have z := f.mark
  have e := (aligned v).2.2
  have b : place p (pair p q+1)=place p (pair p q)-1 := Flow.nextSite _ _
  have := Depth.nearSpot r.slot r.side
  have := w.size
  have := v.grows
  unfold Depth.slot at e
  rw [localOr,b]
  constructor
  · intro u
    cases m : r.side
    · rw [m] at z
      rw [show place p (pair p q)-1=Depth.spot r.slot false by simp [Depth.spot];omega,z,Bool.or_true]
    rw [m] at z
    rw [show place p (pair p q)=Depth.spot r.slot true by simp [Depth.spot];omega,z,Bool.true_or]
  intro u
  by_cases m : r.slot=q.slot
  · exact m
  rw [f.clear _ (by omega) (by omega),f.clear _ (by omega) (by omega)] at u
  contradiction

theorem test (h : Seed x j) (g : Bridge.Ready x p) (v : Pass x j p q)
    (u : Above y x q) (t : Timed p r) (a : Bridge.Ready y r) :
    r.slot=q.slot ↔ localOr y q.tick p (pair p q)=true := by
  rw [trigger v a (lower h g v u t a),locked h g v u t]

end Rule30.WriteChain.Select.Bank.Vote.East.Route
