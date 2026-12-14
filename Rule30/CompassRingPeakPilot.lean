import Rule30.CompassRingPeakMark
import Rule30.CompassRingPeakFlow
import Rule30.CompassPilotMinimal

/-!
For the pilot, a 70-state classifier fed by the emitted bits
detects marking on any pass. At the unique terminal record it
issues a single pulse exactly on the accepting inputs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Peak
open Pulse (Word)
open CTS (initial next)
open Plan (pilot)

def signal : Row → Nat → Prop :=
  alarm Pilot.transition 0 (fun k => Pilot.flag k=true)

theorem exact (w : Word) (u : Nat) :
    signal (code.row w) u ↔ u=14*scale w.length-launch 0 w ∧ Pilot.marked w := by
  rw [signal,finished,delay,Pilot.correct]

theorem detects (w : Word) :
    Halts next Plan.pilot.marked (initial Plan.pilot.prog w) ↔ ∃ u, signal (code.row w) u := by
  simp only [exact]
  exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,_,h⟩ => h⟩

theorem agrees (w : Word) :
    (∃ u, signal (code.row w) u) ↔
    ∃ m t, Runs (compile Plan.pilot) (code.row w) m t ∧
      run (code.row w) (32*t) (119+↑(32*t:Nat))=true :=
  (detects w).symm.trans (Ring.pilot _)

theorem early (w : Word) :
    (∃ t u, Link (code.row w) t u ∧ hue (code.row w) t=12 ∧ hue (code.row w) u=8) ↔
    Plan.pilot.during (initial Plan.pilot.prog w) w.length :=
  firstPass Plan.pilot rfl w

end Rule30.Rotor.Front.Pair.Compass.Ring.Peak
