import Rule30.QueueDialParityRun

/-! Each literal high adds one independent stride. The contact lies strictly inside the live command even when the wait contains many periods. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
local notation "payload" => Duplex.P
local notation "image" => Track.emit payload


def launch (x : Word) := timing (program payload) (input (source x)) (rank x)
def epoch (x : Word) := age 0 (input (source x))
def scale (x : Word) := 4*unit*rank x+unit+7+2*weight x
def board (x : Word) : QueueVeto.FuseTrack.Trial :=
  ⟨payload,source x,rank x,2^rank x*scale x-epoch x⟩
def turns (x : Word) :=
  (unit+7+2*weight x-(2*Binary.body (tape x)+5))/4
def lag (x : Word) := 2^rank x*(4*turns x+1)

variable {n : Nat} {x : Word}

theorem advanced (h : Fits n x) :
    (input (source x)).length<rank x ∧ 10≤rank x ∧ x.length≤rank x := by
  rw [Weave.length,sourceLength h,rank];have := big h;omega

theorem parity (h : Fits n x) :
    2*Binary.body (tape x)+5+4*turns x=unit+7+2*weight x := by
  have u := small h
  obtain ⟨w,z⟩ := List.head?_eq_some_iff.mp (vote h)
  rw [z,Binary.body] at u
  rw [turns,z,Binary.body,odd]
  unfold unit
  by_cases e : weight x%2=1
  · rw [decide_eq_true e,Bool.toNat_true];omega
  rw [decide_eq_false e,Bool.toNat_false];omega

theorem interior (h : Fits n x) : lag x<extra (rank x) := by
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos (rank x))
  have y := parity h
  have z := (advanced h).2.2
  have l := bound x
  unfold unit at *;omega

theorem current (h : Fits n x) : live (program payload) (input (source x)) (rank x) :=
  fun i l => moving h i (by omega)

theorem present (h : Fits n x) :
    epoch x+launch x=stamp (rank x) (tape x) :=
  reaches (c:=(board x).clock) rfl (current h)

theorem scheduled (h : Fits n x) :
    (board x).u=launch x+2^rank x*(4*turns x) := by
  have g : stamp (rank x) (tape x)+2^rank x*(4*turns x)=2^rank x*scale x := by
    rw [stamp,age,dwell,←Nat.mul_add,←Nat.mul_add]
    apply congrArg (fun t => 2^rank x*t)
    have := parity h;unfold scale;omega
  change 2^rank x*scale x-epoch x=_
  rw [←g,←present h,Nat.add_assoc,Nat.add_sub_cancel_left]

theorem readingAt (h : Fits n x) :
    (board x).lag=launch x+lag x := by
  rw [QueueVeto.FuseTrack.Trial.lag,scheduled h,lag,Nat.mul_add,Nat.mul_one,Nat.add_assoc];rfl

theorem span (h : Fits n x) :
    launch x<(board x).lag ∧ (board x).lag<timing (program payload) (input (source x)) (rank x+1) := by
  obtain ⟨s,y,_,z⟩ := move (p:=program payload) (w:=input (source x)) (board x).loaded rfl (moving h)
  rw [readingAt h,←z]
  exact ⟨Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos _) (by omega)),
    Nat.add_lt_add_left (Nat.lt_of_lt_of_le (interior h) y) _⟩

theorem launched (h : Fits n x) :
    Route (board x).clock (shape (program payload)) (rank x) (launch x) :=
  (route (p:=program payload) (w:=input (source x)) (board x).loaded rfl ..).mpr ⟨current h,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
