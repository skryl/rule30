import Rule30.CompassQueueFlareColumnHistory
import Rule30.CompassQueueFlareColumnPrograms
import Rule30.CompassQueueFlareGroveContact

/-! The live site-10 intervention reverses the one-column verdict
at every potential trial of each of the three installations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
open Pulse (Word)
open Bell.Crest.Scan.Relay (Form Before)
open Flare.Relay (target atStep)

variable {w : Word} {d k : Nat}

theorem panelEdit (h : Before w (3*k+1)) :
    reverses (Bell.Crest.Scan.Panel.code.row w) (Bell.Crest.Scan.Panel.tickAt k)
      (target.marked (atStep w (3*k+1))) := by
  obtain ⟨a,c,p⟩ := Bell.Crest.Scan.Panel.signal h
  apply intervention (armed _) _ (Bell.Crest.Scan.Panel.atPin _) a c p
  have b := Bell.Crest.Scan.Panel.quiet h
  rw [Bell.Crest.Scan.Panel.schedule] at b
  rw [Bell.Crest.Scan.Panel.encoded]
  exact b

theorem cutEdit (f : Form w) (h : Before w (3*k+1)) :
    reverses (Cut.Double.install.row w) (Cut.Double.testAt k)
      (target.marked (atStep w (3*k+1))) := by
  obtain ⟨a,c,p⟩ := Cut.Double.signal f h
  apply intervention (Cut.Double.armed _) _ (Cut.Double.trialTime _).symm a c p
  have z := Cut.Double.quiet f h
  rwa [Cut.Double.schedule] at z

theorem groveEdit (l : w.length=2^d) (h : Grove.Before d w (Grove.stepAt k)) :
    reverses (Grove.code.row (Grove.input d w)) (Cut.Double.testAt k)
      (Grove.target.marked (Grove.atStep (Grove.input d w) (Grove.stepAt k))) := by
  have b := Cut.Double.readAt (Grove.form _ _) (Grove.alignedVisit l h)
  rw [←h.visible l,Grove.atContact l k,b.2.2.2.2.2,Grove.installed l]

  exact cutEdit (Grove.form d w) (Grove.alignedVisit l h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
