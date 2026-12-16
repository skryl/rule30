import Rule30.TrackVoltageHeard
import Rule30.DoubleRelayBobbinScriptSource

namespace Rule30.TrackSignal.Beacon
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Track (machine Approaches boundary Ends)
open Track.Timing (ten warning)

/-! The same single-cell voltage test and edge measurements for
three fixed payloads, including the rewindable script interpreter. -/

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem fixed :
    Sends Track.Fixed.P ((Span.code Track.Fixed.P).row (Track.Fixed.input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (correct _ _ (Track.Fixed.approaches p s) (List.length_pos_iff.mpr Track.Fixed.nonempty)).trans
    (Track.Fixed.correct p s)

theorem twin :
    Sends Track.Twin.Fixed.P ((Span.code Track.Twin.Fixed.P).row (Track.Twin.Fixed.seed p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (correct _ _ (Track.Twin.approaches Universal.program (Universal.initial p s))
    (List.length_pos_iff.mpr Track.Twin.Fixed.nonempty)).trans (Track.Twin.Fixed.correct p s)

theorem scriptApproaches : Approaches Script.payload (Script.word p s) :=
  Script.alphabet.approaches Script.machine (Script.Deck.nonempty Script.program)
    (Script.Deck.present (Script.initial p s))
    (Script.Deck.correct Script.program (Script.initial p s)).1

theorem script :
    Sends Script.payload ((Span.code Script.payload).row (Script.input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (correct _ _ (scriptApproaches p s) (Script.alphabet.program_pos _)).trans (Script.fixed p s)

end Rule30.TrackSignal.Beacon
