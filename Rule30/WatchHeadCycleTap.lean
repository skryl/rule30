import Rule30.WatchHeadCycleRun
import Rule30.WatchHeadCycleEdit

/-!
The second launch has a common ray for all nonempty inputs. On
every positive tape it carries a one at the first genuine mark.
The diagnostic flips this same physical site, with no other edits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle
open FirstMark (Input tape)

def site (k : Input) := (boardOf k).tap 4+↑(firstDelay k)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
private theorem value (k : Input) (h : tape k≠[]) :
    (Watched.Control.Motion.Vault.Ray.walk (upper (tape k)) (firstDelay k)).testBit 9=yes k := by
  cases k <;> first | contradiction | decide +kernel

theorem bit (k : Input) (h : tape k≠[]) :
    run (encode.row (tape k)) (firstDelay k) (site k)=yes k := by
  rw [prepared,site,senderRay]
  have g := (top (tape k)).run (firstDelay k) 9
  exact g.trans (value k h)

theorem atLaunch (k : Input) (h : tape k≠[]) :
    run (encode.row (tape k)) (firstDelay k) (site k)=true ↔
      goal.marked (source (tape k) 1) := by
  rw [bit k h]
  exact ⟨second k,fun m => (classification k).mp ⟨1,m⟩⟩

def changedBit (k : Input) := perturbed k (firstDelay k) (site k)

theorem suppress (k : Input) (h : yes k=true) :
    Watched.alarm.eventually (encode.row (tape k)) ∧
    ¬Watched.alarm.eventually (changedBit k) := by
  rw [prepared,changedBit,site,senderRay]
  refine ⟨(verdict (pulse k).2).mpr h,?_⟩
  cases k with
  | i => exact firstSender
  | zi => exact firstOriginal
  | ii => exact afterWrite
  | _ => contradiction

theorem distinct :
    Watched.Control.First (changedBit .zz) 327 ∧
    ¬Watched.alarm.eventually (changedBit .iz) := by
  unfold changedBit site
  rw [senderRay,senderRay]
  exact ⟨gain,staysQuiet⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle
