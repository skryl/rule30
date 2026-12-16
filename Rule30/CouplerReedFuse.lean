import Rule30.CouplerReedPanel
import Rule30.CouplerNandCut
import Rule30.CopperFuseSwitch

/-! With no change to the receiver, the generated two-input gate
produces the same stationary word two ticks later. -/
namespace Rule30.Coupler.Reed
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open QueueVeto.Contact (Onset)
open Copper
open Loop (Setup evolve)
open Flag (span entry roof pos medium rank header offset lag pin)
open Ruler (frame)
open DoubleTape (Returns)
open Duo (active negative)
open Fuse (start plate)
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable (q : Setup) (a b : Bool)

theorem fusePast : Prepared (start q a b) (span q) :=
  fromEast q (Fuse.upright q a b)

variable (m : 2^600∣q.w)
include m

theorem fuseFirst (h : active a b) :
    Onset (report (start q a b)) (span q+978) ∧
    Onset (word (start q a b)) (span q+978) := by
  obtain ⟨u,v⟩ := (Fuse.ready q.k a b).fire h
  exact first (fusePast q a b) u v (by decide) (by decide)
    (fun i l => transfer q (fun j g => Fuse.atRank q a b j g m) i (by omega))

theorem fuseNever (t : Nat) :
    ¬report (start q true true) t ∧ ¬word (start q true true) t := by
  apply quiet (fusePast q true true) (p:=2) _ _ t
  · rw [Fuse.idle q m,Fuse.restored]
    exact (Fuse.ready _ _ _).1
  rw [Fuse.idle q m,Fuse.restored]
  exact (Fuse.ready _ _ _).lock.1

theorem fuseEvent :
    ((∃t, report (start q a b) t) ↔ active a b) ∧
    ((∃t, word (start q a b) t) ↔ active a b) := by
  by_cases h : active a b
  · obtain ⟨f,g⟩ := fuseFirst q a b m h
    exact ⟨iff_of_true ⟨_,f.1⟩ h,iff_of_true ⟨_,g.1⟩ h⟩
  obtain ⟨rfl,rfl⟩ := negative h
  exact ⟨iff_of_false (fun ⟨t,g⟩ => (fuseNever q m t).1 g) h,
    iff_of_false (fun ⟨t,g⟩ => (fuseNever q m t).2 g) h⟩

theorem fuseWire :
    let x := start q a b
    let S := span q
    run x (S+43) 8=run x (S+2) 29 ∧ run x (S+43) 8=(!(a && b)) := by
  have h : run (start q a b) (span q+43) 8=(!(a && b)) := by
    rw [Fuse.launched q a b m _ _ (by decide)]
    exact (Fuse.ready q.k a b).veto.1
  exact ⟨h.trans (Fuse.wire _ _ _ m).symm,h⟩

end Rule30.Coupler.Reed
