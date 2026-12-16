import Rule30.FlareTrackBeatTimed
import Rule30.FlareTrackBeatChannel

/-! The same packet word gives a stationary halt alarm on any orbit supplying the timed phase stream. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Beat
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine)
set_option Elab.async false
variable {α : Type} {P u v : Word} {k h j t i : Nat} {a : Alphabet α}
  {c : Controller α} {w : List α}

open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.TrackPort
open Weave.Counter (Program)

variable {n m : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n)) {x : Row}

/-- Physical receiver correctness conditional on delivery.
Finding a physical serializer for all inputs is a separate obligation. -/
theorem detector (d : supplies x m (sends p s)) :
    Column.detects x ↔ Halts (Two.step p) (Two.stopped p) s :=
  (localAlarm d).trans (timed p s)

theorem detectorTag (d : supplies x m (sends p s)) :
    Column.detects x ↔ Halts CTS.next CTS.halted (CTS.initial (Binary.source p) (Binary.input p s)) :=
  (localAlarm d).trans (timedTag p s)

theorem heartbeat (d : supplies x m (sends p s)) :
    Column.Heartbeat.intact x ↔ ¬Halts (Two.step p) (Two.stopped p) s := by
  rw [permanent d,timed]

theorem missed (d : supplies x m (sends p s)) :
    (∃ t,Column.Heartbeat.lost x t) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (missedHigh d).trans (timed p s)

end Rule30.DoubleRelay.Bobbin.Track.Beat
