import Rule30.TrackTripletReturn
import Rule30.DoubleRelayBobbinTrackLatchScript

namespace Rule30.TrackTriplet
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open TrackClock
open Latch (table)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

open TrackChime (next value adjacent adjust)

theorem arrivalBound (P w : Word) (d n : Nat) : n≤arrival P w d n := by
  induction n with
  | zero => omega
  | succ n ih => exact Nat.lt_of_le_of_lt ih (growing P w d (Nat.lt_succ_self n))

/-- Ignore any finite prefix of the selected high dates.
A positive run has a complete timing witness after that prefix. -/
theorem repeats (h : Latch.Emitter P w H) (d t : Nat) :
    (∃a b c,t≤a ∧ close (pulses P w d) a b c ∧ rhythm a b c) ↔ H := by
  constructor
  · rintro ⟨a,b,c,_,l,r⟩
    exact sound h ⟨a,b,c,l,r⟩
  intro e
  obtain ⟨j,f⟩ := h.stable e
  obtain ⟨s,u⟩ := f (t+1)
  have x := terminal h s u d
  exact ⟨_,_,_,Nat.le_trans (by omega) (arrivalBound P w d _),x⟩

theorem persists (h : Latch.Emitter P w H) (p : d%35=adjust w) (t : Nat) :
    (∃a b c,t≤a ∧ close (pulses P w d) a b c ∧ lock a b c) ↔ H := by
  constructor
  · rintro ⟨a,b,c,_,l,r⟩
    exact sound h (listens ⟨a,b,c,l,r⟩)
  intro e
  obtain ⟨j,f⟩ := h.stable e
  obtain ⟨s,u⟩ := f (t+1)
  obtain ⟨x,r⟩ := terminal h s u d
  refine ⟨_,_,_,Nat.le_trans (by omega) (arrivalBound P w d _),x,?_⟩
  have := firstLock h s p
  have := x.1.2.1
  have := x.2.2.1
  unfold rhythm at r
  unfold lock
  omega

theorem necessary (h : Latch.Emitter P w H) (d : Nat) : alarm (pulses P w d) ↔ H := by
  refine ⟨sound h,fun e => ?_⟩
  obtain ⟨a,b,c,_,l,r⟩ := (repeats h d 0).mpr e
  exact ⟨a,b,c,l,r⟩

theorem alignedLock (h : Latch.Emitter P w H) (p : d%35=adjust w) :
    locked (pulses P w d) ↔ H := by
  refine ⟨fun a => sound h (listens a),fun e => ?_⟩
  obtain ⟨a,b,c,_,l,r⟩ := (persists h p 0).mpr e
  exact ⟨a,b,c,l,r⟩

variable (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

/-- Same fixed eight-rule nonerasing program, arbitrary two-counter code
and starting counters on its tape. Event selection still uses Walker. -/
theorem script (d : Nat) :
    alarm (TrackChime.events Latch.Script.program (Latch.Script.tape q s) d) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  necessary (Latch.Script.correct q s) d

theorem scriptLock (p : d%35=adjust (Latch.Script.word q s)) :
    locked (TrackChime.events Latch.Script.program (Latch.Script.tape q s) d) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  alignedLock (Latch.Script.correct q s) p

end Rule30.TrackTriplet
