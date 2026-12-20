import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestThreePreset

/-!
Initialize all eight physical counts using a fixed-size command.
Activation and initial value are independent. Only the data source
chooses between the two feedback laws.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
open Carrier (ray)
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000

theorem highCheck : ∀e u q,
    let z := scan (fringe (outgoing false e u q)) 4410
    1705<z.1 ∧ z.2.testBit 1705=e := by decide +kernel

structure Running (x : Row) (t : Nat) (b e u q : Bool) : Prop where
  mode : At x t b u q
  first : b=false → stored x (t+4008)=e

variable {x : Row} {t : Nat} {b e u q : Bool}

theorem Loader.runAll (h : Loader (ray x t) b e u q) : Running x (t+1620) b e u q := by
  refine ⟨h.active,?_⟩
  intro z
  subst b
  obtain ⟨a,d⟩ := highCheck e u q
  have g := h.ready.1.run h.ready.2 4410
  rw [show t+1620+4008=t+1218+4410 by omega]
  exact (g _ a).symm.trans d

theorem Running.start (h : Running x t b e u q) :
    let s := t+4008
    selector x s=b ∧ lo x s=q ∧ hi x s=u ∧ stored x s=(if b then (q == u) else e) := by
  obtain ⟨a,c,d,f,_⟩ := h.mode.physical
  refine ⟨a,c,d,?_⟩
  cases b
  · exact h.first rfl
  exact f rfl

theorem Running.accumulate (h : Running x t false e u q) (k : Nat) :
    triple x (visit t k)=(q.toNat+2*u.toNat+4*e.toNat+3*k)%8 := by
  induction k with
  | zero =>
    rw [show visit t 0=t+4008 by rfl,triple,pair,h.start.2.1,h.start.2.2.1,h.first rfl]
    cases e <;> cases u <;> cases q <;> decide
  | succ k ih =>
    rw [show visit t (k+1)=visit t k+3 by unfold visit;omega,
      ((h.mode.continues k).2.2.2 rfl).2,ih]
    omega

theorem Running.compare (h : Running x t true e u q) (k : Nat) :
    pair x (visit t k)=(q.toNat+2*u.toNat+k)%4 ∧
    stored x (visit t k)=(lo x (visit t k)==hi x (visit t k)) := by
  exact ⟨by simpa using h.mode.total k,(h.mode.continues k).2.2.1 rfl⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
