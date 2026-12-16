import Rule30.TrackDuetSame

namespace Rule30.TrackDuet
open ForwardLoom.B75.Meter
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false
set_option maxHeartbeats 450000
open ForwardLoom.Spur (heads)
open Queue (skip production)
open TrackChorus (A Heard)

open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

variable {e : Encoding} {Q w : Word} {H : Prop}
    (y : Fixed e) (g : Latch.Emitter Q w H)

include y g in
theorem hookup (k : Nat) :
    Hit (screen (Latch.table Q) (e.row (Weave.input w)) (Weave.input w).length) k ↔
      TrackClock.hit (TrackClock.train Q w) k := listen g.ongoing (y _) k

include y g in
theorem eventual (n : Nat) :
    (∃k,Hit (screen (Latch.table Q) (e.row (Weave.input w)) (Weave.input w).length)
      (n+k)) ↔ H := by
  rw [←TrackClock.listen g n]
  simp only [TrackClock.reports,hookup y g,TrackClock.lateHit]

include y g in
theorem alarm : Raised (Latch.table Q) (e.row (Weave.input w)) ↔ H := by
  rw [length (y _)]
  simpa only [Alarm,Nat.zero_add] using eventual y g 0

include y g in
theorem periodic :
    (∃k,∀i,Hit (screen (Latch.table Q) (e.row (Weave.input w))
      (Weave.input w).length) (k+i) ↔ i%40=0) ↔ H := by
  simp only [hookup y g]
  exact TrackClock.periodic g

variable {m : Nat} (p : Program (Fin m)) (c : Two.Config (Fin m))

include y in
theorem script :
    Raised Latch.Script.program (e.row (Latch.Script.tape p c)) ↔
      Halts (Two.step p) (Two.stopped p) c :=
  alarm y (Latch.Script.correct p c)

include y in
theorem interpreter :
    Raised Latch.Fixed.program (e.row (Latch.Fixed.tape p c)) ↔
      Halts (Two.step p) (Two.stopped p) c :=
  alarm y (Latch.Fixed.correct p c)

include y in
theorem repeats :
    (∃k,∀i,Hit (screen Latch.Fixed.program (e.row (Latch.Fixed.tape p c))
      (Latch.Fixed.tape p c).length) (k+i) ↔ i%40=0) ↔
      Halts (Two.step p) (Two.stopped p) c :=
  periodic y (Latch.Fixed.correct p c)

theorem assisted :
    ∃e : Encoding,Fixed e ∧
      ∀{m : Nat} (p : Program (Fin m)) (c : Two.Config (Fin m)),
        Raised Latch.Fixed.program (e.row (Latch.Fixed.tape p c)) ↔
          Halts (Two.step p) (Two.stopped p) c := by
  obtain ⟨e,y⟩ := fixed
  exact ⟨e,y,fun p c => interpreter y p c⟩

end Rule30.TrackDuet
