import Rule30.CouplerStripeSelectBankVoteEastRouteChart

/-! The clock, the selected source and all the earlier
answer bits depend only on sites through the source marker. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Route
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Bridge (Point marker place pair localOr)

variable {x y : Row} {s j k i : Nat} {p q : Point} {b : Bool}

theorem clock (u : Shared (-14) y x) (a : Clock x s) : Clock y s := by
  refine ⟨a.1,a.2.1,?_⟩
  exact fun r e => (u.after s r e).trans ((a.2.2 r e).trans (u r e).symm)

theorem scale (u : Shared (-14) y x) (f : Scale x s) : Scale y s :=
  ⟨clock u f.clock,fun r e => f.first r (clock (fun i l => (u i l).symm) e)⟩

theorem east (g : Bridge.Ready x p) (u : Shared (Depth.slot p.slot+1) y x) :
    Shared (-14) y x := by
  change Visit x p.tick p.slot p.side at g
  have l := g.size
  exact fun i e => u i (by unfold Depth.slot;omega)

theorem keep (g : Bridge.Ready x p) (u : Shared (Depth.slot p.slot+1) y x) :
    Bridge.Ready y p := by
  have v := east g u
  change Visit x p.tick p.slot p.side at g
  exact ⟨clock v g.tick,g.size,Depth.sameGap g.gap (u.after _)⟩

theorem origin (h : Seed x j) (v : Bridge.Ready x p) (u : Shared (Depth.slot p.slot+1) y x) :
    Link y p.tick p.slot p.side := kept h v u

theorem preceding (l : p.slot<q.slot) (u : Shared (Depth.slot q.slot+1) y x) :
    Shared (Depth.slot p.slot+1) y x :=
  fun i e => u i (by unfold Depth.slot at *;omega)

theorem unchanged (v : Pass x j p q) (u : Shared (Depth.slot q.slot+1) y x) :
    Pass y j p q := by
  have l := v.grows
  have e := (aligned v).2.2
  refine ⟨keep v.ready u,v.timed,l,?_⟩
  have a : Shared (place p (pair p q)+1) y x := fun i b => u i (by omega)
  rw [(Bridge.sameSchedule a j).2 _ (Nat.le_refl _)]
  exact v.reached

end Rule30.WriteChain.Select.Bank.Vote.East.Route
