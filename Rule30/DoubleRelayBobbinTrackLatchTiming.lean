import Rule30.DoubleRelayBobbinTrackLatchGaps
import Rule30.DoubleRelayBobbinTrackLatchFixed
import Rule30.DoubleRelayBobbinTrackLatchScript

/-! On either fixed universal eight-appendant table, every suffix of
the read dates and every suffix of the launch dates admits the same
timing-only test. A restart needs no initial phase or prior history. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

namespace Clock
variable {P v : Word} {H : Prop}

theorem suffix (h : Emitter P v H) (launch : Bool) (r : Nat) :
    TrackClock.reports (fun i => trace P v launch (r+i)) ↔ H := by
  rw [←timing h launch r 0 0,TrackClock.window]
  simp only [TrackClock.reports,restarted _ (rising P v launch)]
  simp only [TrackClock.hit,TrackClock.gap,Nat.add_assoc]

theorem periodic (h : Emitter P v H) (launch : Bool) (r a e : Nat) :
    (∃k,∀i,TrackClock.notice (restart (trace P v launch) r a e) (k+i)=true ↔ i%40=0) ↔ H := by
  constructor
  · rintro ⟨k,b⟩
    exact (timing h launch r a e).mp ⟨k+0,(b 0).mpr rfl⟩
  intro x
  obtain ⟨j,y⟩ := (permanent h).mpr x
  refine ⟨j+39*r+20,?_⟩
  intro i
  rw [TrackClock.firing]
  simp only [restarted _ (rising P v launch)]
  constructor
  · rintro ⟨k,p,g⟩
    rw [show r+k=j+(40*r+i) by omega,y] at g
    omega
  intro z
  exact ⟨j+39*r+i,by omega,by rw [show r+(j+39*r+i)=j+(40*r+i) by omega,y];omega⟩

end Clock

namespace Fixed
variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem timing (launch : Bool) (r a e : Nat) :
    (∃k,TrackClock.notice (Clock.restart (Clock.trace P (word p s) launch) r a e) k=true) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  Clock.timing (correct p s) launch r a e

theorem periodic_timing (launch : Bool) (r a e : Nat) :
    (∃k,∀i,TrackClock.notice (Clock.restart (Clock.trace P (word p s) launch) r a e) (k+i)=true ↔
      i%40=0) ↔ Halts (Two.step p) (Two.stopped p) s :=
  Clock.periodic (correct p s) launch r a e

theorem strobes (r : Nat) :
    TrackClock.reports (fun i => TrackClock.strobes program (tape p s) (r+i)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  Clock.suffix (correct p s) false r

theorem launches (r : Nat) :
    TrackClock.reports (fun i => TrackClock.starts program (tape p s) (r+i)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  Clock.suffix (correct p s) true r

end Fixed

namespace Script
variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem timing (launch : Bool) (r a e : Nat) :
    (∃k,TrackClock.notice (Clock.restart (Clock.trace P (word p s) launch) r a e) k=true) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  Clock.timing (correct p s) launch r a e

theorem periodic_timing (launch : Bool) (r a e : Nat) :
    (∃k,∀i,TrackClock.notice (Clock.restart (Clock.trace P (word p s) launch) r a e) (k+i)=true ↔
      i%40=0) ↔ Halts (Two.step p) (Two.stopped p) s :=
  Clock.periodic (correct p s) launch r a e

theorem strobes (r : Nat) :
    TrackClock.reports (fun i => TrackClock.strobes program (tape p s) (r+i)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  Clock.suffix (correct p s) false r

theorem launches (r : Nat) :
    TrackClock.reports (fun i => TrackClock.starts program (tape p s) (r+i)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  Clock.suffix (correct p s) true r

end Script

end Rule30.DoubleRelay.Bobbin.Track.Latch
