import Rule30.TrackBeaconClock
import Rule30.TrackBeaconTrain
import Rule30.DoubleRelayBobbinTrackTwinSource

/-! Both binary compilers and the fixed interpreter use exactly
the same external Visit procedure and the same moving tap addresses.
The first report can be any chosen copy, including any of the four
live commands that precede the empty visit. -/
namespace Rule30.TrackBeacon
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false

variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

theorem binaryWord : Binary.word p s≠[] :=
  (Weave.Counter.Small.symbols m).nonempty _ ((Weave.Counter.Small.symbols m).represents
    (Weave.Counter.Small.machine p) (Weave.Counter.Small.present s))

theorem twinWord : Twin.word p s≠[] :=
  (Twin.symbols m).nonempty _ ((Twin.symbols m).represents (Twin.controller p) (Twin.present s))

theorem binary (q : Clock) {i : Nat} (h : i≤4) :
    Report q (board q (Binary.payload p) (Binary.word p s)) i ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (report q _ (binaryWord p s) h).trans (Binary.correct p s)

theorem twin (q : Clock) {i : Nat} (h : i≤4) :
    Report q (board q (Twin.payload p) (Twin.word p s)) i ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (report q _ (twinWord p s) h).trans (Twin.correct p s)

theorem burst (q : Clock) :
    (∃K,Train q (board q (Twin.payload p) (Twin.word p s)) K) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (present q _ (twinWord p s)).trans (Twin.correct p s)

def install (p : Program (Fin m)) (s : Two.Config (Fin m)) :=
  board clock Twin.Fixed.P (Twin.word Universal.program (Universal.initial p s))

theorem fixed {i : Nat} (h : i≤4) :
    Report clock (install p s) i ↔ Halts (Two.step p) (Two.stopped p) s :=
  (twin Universal.program (Universal.initial p s) clock h).trans (Universal.fixed p s)

theorem fixedBurst :
    (∃K,Train clock (install p s) K) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (burst Universal.program (Universal.initial p s) clock).trans (Universal.fixed p s)

end Rule30.TrackBeacon
