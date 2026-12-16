import Rule30.TrackChorusMarks

namespace Rule30.TrackChorus
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)
open HiddenTile.Ivy.Fifo (line config)
open ForwardLoom.Spur (heads)
open TrackClock (gap accepts hit strobes reports)
open TrackStack (Cycle Aligned UnitState Boot tape)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

variable {Q w : Word} {H : Prop} (g : Latch.Emitter Q w H)

noncomputable def trace (Q w : Word) := atZero (Latch.table Q) (Weave.input w)

include g in
theorem ongoing (k : Nat) : Prior (Latch.table Q) (Weave.input w) k :=
  fun i _ => g.ongoing i

include g in
theorem accepted (k : Nat) :
    Mark (trace Q w) k ↔ accepts (gap (TrackClock.train Q w) k) := by
  have h : Weave.input w≠[] := g.ongoing 0
  rw [trace,marks h]
  exact and_iff_right (ongoing g _)

include g in
theorem lock (k : Nat) :
    Hit (trace Q w) k ↔ hit (TrackClock.train Q w) k := by
  have h : Weave.input w≠[] := g.ongoing 0
  rw [trace,matchClock h]
  exact and_iff_right (ongoing g _)

include g in
theorem eventual (n : Nat) : (∃k,Hit (trace Q w) (n+k)) ↔ H := by
  rw [←TrackClock.listen g n]
  simp only [TrackClock.reports,lock g,TrackClock.lateHit]

include g in
theorem recurs :
    (∃k,∀i,Hit (trace Q w) (k+i) ↔ i%40=0) ↔ H := by
  simp only [lock g]
  exact TrackClock.periodic g

variable {m : Nat} (p : Program (Fin m)) (c : Two.Config (Fin m))

theorem fixed :
    Alarm (atZero Twin.Fixed.program (Twin.Fixed.seed p c)) ↔
      Halts (Two.step p) (Two.stopped p) c :=
  (stopping (List.length_pos_iff.mpr Twin.Fixed.nonempty)
      (Twin.approaches Universal.program (Universal.initial p c)) (TrackNeedle.nonempty p c)).trans
    (Twin.Fixed.correct p c)

theorem script (n : Nat) :
    (∃k,Hit (atZero Latch.Script.program (Latch.Script.tape p c)) (n+k)) ↔
      Halts (Two.step p) (Two.stopped p) c :=
  eventual (Latch.Script.correct p c) n

theorem persistent :
    (∃k,∀i,Hit (atZero Latch.Fixed.program (Latch.Fixed.tape p c)) (k+i) ↔ i%40=0) ↔
      Halts (Two.step p) (Two.stopped p) c :=
  recurs (Latch.Fixed.correct p c)

end Rule30.TrackChorus
