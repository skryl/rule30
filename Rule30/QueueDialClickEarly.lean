import Rule30.QueueDialClickRun

/-! At the earlier authentic command the clock reads the complemented head exactly. Its ordinary tick still encodes the entire residual tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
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
open Portal (Test)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "FT" => QueueVeto.FuseTrack.Trial

open Tower.Sentry.Canal hiding start
open Solo.Gate (port entry)
open Center.Reverse (word)
open Flare.Focus (aged location)
set_option Elab.async false

namespace Device
variable (a : Device)
def count := Binary.body a.tape+4+2*(a.scale*a.k)

theorem reduced (h : a.active) :
    a.epoch+a.early=2^a.k*(2*Binary.body a.tape+6+4*(a.scale*a.k)) := by
  rw [early,←Nat.add_assoc,a.stamp h,Portal.stamp,age,Portal.dwell,
    show 2*Binary.body a.tape+6+4*(a.scale*a.k)=2*Binary.body a.tape+5+4*(a.scale*a.k)+1 by omega,
    Nat.mul_add (2^a.k) (2*Binary.body a.tape+5+4*(a.scale*a.k)) 1,Nat.mul_one,Nat.mul_add (2^a.k) (2*Binary.body a.tape+5) (4*(a.scale*a.k))]

theorem reached (h : a.active) :
    a.offset+a.date=a.half*a.count := by
  rw [date,time,←Nat.add_assoc,a.warmEnd h,a.reduced h,half,index,count,Nat.pow_succ,
    Nat.mul_assoc a.period,←Nat.mul_add a.period,Nat.mul_assoc (2^a.k) 2]
  congr 1
  rw [←Nat.mul_add]
  congr 1;omega

theorem sense (h : a.active) : decide (a.count%2=1)=(!a.verdict) := by
  obtain ⟨w,z⟩ := List.head?_eq_some_iff.mp h.2.1.2
  rw [count,z,Binary.body,←h.2.2]
  cases vote a.x <;> simp [Nat.mul_add] <;> omega

theorem liveBit (h : a.active) : run a.seed a.date a.point=(!a.verdict) := by
  rw [point,a.sample,a.reached h,half,Nat.mul_assoc]
  change a.ref.row (2^a.index*a.count) (a.ref.tap a.index)=_
  exact (Factor.pulse a.rail a.k a.count).trans (a.sense h)

theorem earliest :
    a.time a.launch<a.date := by
  have z := Nat.two_pow_pos a.k
  rw [date,early,time,time]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) a.ref.positive) _

theorem gap (h : a.active) : a.date<a.ticks := by
  have x := a.small h.2.1
  have y : 16≤a.U := by
    have p := Nat.two_pow_pos a.cap
    rw [Portal.Test.U,Nat.pow_add,show 2^4=16 from rfl];omega
  have e : a.epoch+a.early<a.duration := by
    rw [a.reduced h,duration,Nat.pow_add,Nat.mul_assoc,show 2^2=4 from rfl,repeats,Nat.mul_succ]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
    unfold scale
    omega
  have g := Nat.mul_lt_mul_of_pos_left e (show 0<a.period from a.ref.positive)
  have o := a.warmEnd h
  rw [date,time,ticks];omega

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
