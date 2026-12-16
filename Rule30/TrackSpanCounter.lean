import Rule30.TrackSpanEncoding
import Rule30.DoubleRelayBobbinTrackTwinSource

namespace Rule30.TrackSignal.Span
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Both fixed Track tables, with a new external observer. The
table, the stride and the calibration do not depend on p or s.
This result still requires the observer to select launches. -/

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem binary :
    Report (Track.Binary.payload p) ((code (Track.Binary.payload p)).row (Track.Binary.input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (report _ (Track.Binary.word p s)).trans (Track.Binary.compiled p s)

theorem fixed :
    Report Track.Fixed.P ((code Track.Fixed.P).row (Track.Fixed.input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (report Track.Fixed.P (Track.Binary.word Universal.program
    (Track.Fixed.start (Universal.number p s)))).trans (Track.Fixed.correct p s)

theorem twin :
    Report Track.Twin.Fixed.P ((code Track.Twin.Fixed.P).row (Track.Twin.Fixed.seed p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (report Track.Twin.Fixed.P (Track.Twin.word Universal.program
    (Universal.initial p s))).trans (Track.Twin.Fixed.correct p s)

end Rule30.TrackSignal.Span
