import Rule30.TrackSpoolForecastAlarm
import Rule30.LampStopMaskStream

/-!
One stream of packets per installation supplies the complete X
display and the alarm. A separate, explicit external operation
reads the display, drops vacant slots, and installs the next board.
No source computation or decision about stopping is used to repeat.
-/
namespace Rule30.TrackSpool.Forecast
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track LampStop TritLatch
open Herald (strip written)
set_option Elab.async false
set_option maxHeartbeats 760000

def display (u : Word) := Mask.display (board u) Track.Fixed.P (Herald.count u.length)
def copyOut (u : Word) := Switch.Command.unpack (display u).tape
def reloaded (x n : Nat) := iterateSource copyOut (word x) n
def scene (x n : Nat) := board (reloaded x n)

theorem visible (u : Word) : display u=Plate.substitution Track.Fixed.P (strip u) := by
  rw [display,←Herald.count_eq]
  exact Mask.first _ _ _ _

theorem copies (u : Word) : copyOut u=written Track.Fixed.P u := by
  rw [copyOut,visible]
  exact Switch.Command.recover _

theorem prepared (x n : Nat) : scene x n=supply x n := by
  rw [scene,reloaded,show copyOut=written Track.Fixed.P from funext copies];rfl

theorem current {w : List Symbol} {u : Word} (g : Ready control w) (f : Front alphabet control w u) :
    let x := CTS.initial Track.Fixed.source (Weave.input u)
    let i := Switch.Command.index u.length
    display u=iterateSource CTS.next x (Code.elapsed x i) ∧
    (∀t,pulse.fires (run (board u) t) ↔ date u.length≤t ∧
      (t-date u.length)%17=0 ∧ (Track.step control w)[0]?=some finalLetter) ∧
    (kind control w≠.halt → Front alphabet control (Track.step control w) (copyOut u)) := by
  have m := Weave.Counter.Small.nonempty Universal.program
  have e := (projection alphabet control m g f).1
  refine ⟨?_,?_,?_⟩
  · rw [Code.source,visible]
    change _=Code.epoch (Weave.start (Track.machine (alphabet.program control)).compile (false,u))
      (2*(Herald.depth u+2))
    rw [Weave.at_round,Weave.Machine.simulated,selected _ _ _ e]
    rfl
  · intro t
    rw [train,←detects,literal g f]
  intro d
  rw [copies]
  exact returns _ _ m g f d

theorem physical {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) :
    let x := Universal.number p s
    ((∃n,pulse.eventually (scene x n)) ↔ Halts (Two.step p) (Two.stopped p) s) ∧
    (∀ i j,pulse.eventually (scene x i) → pulse.eventually (scene x j) → i=j) := by
  simp only [prepared]
  exact ⟨recognized p s,fun _ _ => oneBoard⟩

end Rule30.TrackSpool.Forecast
