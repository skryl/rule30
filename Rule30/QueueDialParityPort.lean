import Rule30.QueueDialParityTime

/-! The contact equals the raw voltage of the uniquely parsed launch. Every intervening whole-period repetition occurs in that same command. -/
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


variable {n : Nat} {x : Word}

def voltage (x : Word) := run (board x).seed (board x).ticks (board x).site
def ray (x : Word) := (board x).clock.tap (rank x+1)
def pulseAt (x : Word) (q : Nat) :=
  frame ((board x).clock.row (launch x)) ((board x).clock.P*(2^rank x+2^(rank x+2)*q)) (ray x)

theorem parseAt (h : Fits n x) (k : Nat) (v : Word) :
    probe (board x).clock (raw (program payload)).length
      ((board x).clock.row (launch x)) k v=true ↔ rank x=k ∧ v=tape x :=
  reading (c:=(board x).clock) rfl (current h) k v

theorem active (h : Fits n x) (q : Nat) (l : q≤turns x) :
    launch x+2^rank x+2^(rank x+2)*q<
      timing (program payload) (input (source x)) (rank x+1) := by
  have y := (span h).2
  rw [readingAt h,lag,Nat.mul_add,Nat.mul_one] at y
  rw [Nat.pow_add,show 2^2=4 from rfl,Nat.mul_assoc]
  have z := Nat.mul_le_mul_left (2^rank x) (Nat.mul_le_mul_left 4 l);omega

theorem sameTap (h : Fits n x) (q : Nat) : pulseAt x q=voltage x := by
  have r := (board x).clock.decrease (rank x+1)
  have p := (board x).clock.periodic (launch x+2^rank x) (rank x+2) q (ray x) r
  have f := (board x).rawTap
  rw [pulseAt,←Clock.add,←Nat.add_assoc,p]
  change _=run _ _ _
  rw [←f,←Clock.add,scheduled h,show (board x).j=rank x from rfl,Nat.add_right_comm]
  rw [←Nat.mul_assoc,show 2^rank x*4=2^(rank x+2) from (Nat.pow_add 2 (rank x) 2).symm]
  exact ((board x).clock.periodic _ _ _ _ r).symm

private theorem witness (h : Fits n x) :
    ∃v,(board x).epoch+(board x).u=age (board x).j v ∧ v.headD true=(tape x).headD true := by
  obtain ⟨v,w⟩ := Tempo.code (Binary.body (tape x)+2*(unit*rank x+turns x))
  refine ⟨v,?_,?_⟩
  · rw [scheduled h,←Nat.add_assoc,show (board x).epoch=epoch x from rfl,present h,
      show (board x).j=rank x from rfl,stamp,age,age,dwell,w,←Nat.mul_add,←Nat.mul_add]
    apply congrArg (fun t => 2^rank x*t)
    unfold unit;omega
  have d (u : Word) : (u.headD true).toNat+Binary.body u%2=1 := by
    cases u with
    | nil => rfl
    | cons a u => cases a <;> simp [Binary.body] <;> omega
  have f := d v
  have y := d (tape x)
  generalize v.headD true=a at *
  generalize (tape x).headD true=b at *
  cases a <;> cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] at * <;> first | rfl | omega

theorem ready (h : Fits n x) : QueueVeto.FuseTrack.Ready (board x).seed (board x).ticks := by
  obtain ⟨v,d,_⟩ := witness h
  exact (board x).gap (advanced h).2.1 v d

theorem value (h : Fits n x) : voltage x=odd x := by
  obtain ⟨v,d,y⟩ := witness h
  obtain ⟨w,z⟩ := List.head?_eq_some_iff.mp (vote h)
  have f : voltage x=(tape x).headD true := ((board x).contact v d).trans y
  rw [f,z];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
