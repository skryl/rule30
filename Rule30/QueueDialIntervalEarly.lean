import Rule30.QueueDialIntervalRun

/-! The generated raw contact is exactly one tap stride after the launch at rank k. The count and calibration are even turns at that date. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Interval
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
open TrackReturn (bisect finds)
open Flare.Focus (aged location)
set_option Elab.async false

namespace Device
variable (a : Device)

def count := Binary.body a.tape+3+2*(a.scale*a.k+Parity.weight a.u)

theorem reached (h : a.active) :
    a.start+a.early=startAt a.ref a.k+a.b.toNat+2^(a.k+1)*a.count := by
  have z := a.stamp h
  rw [Portal.stamp,age,Portal.dwell,←Nat.mul_add] at z
  rw [start,early,pre,count,stride,index,Nat.pow_succ,Nat.mul_assoc]
  have e : 2*(Binary.body a.tape+3+2*(a.scale*a.k+Parity.weight a.u))=
      2*Binary.body a.tape+5+4*(a.scale*a.k)+1+(2*Parity.weight a.u+2*Parity.weight a.u) := by omega
  rw [Nat.mul_assoc (2^a.k) 2 (Binary.body a.tape+3+_),e,Nat.mul_add (2^a.k) _ (2*Parity.weight a.u+_),Nat.mul_add (2^a.k) _ 1,
    Nat.mul_one,←z,Nat.mul_add (2^a.k)]
  omega

theorem sense (h : a.active) :
    decide (a.count%2=1)=vote a.x := by
  obtain ⟨w,z⟩ := List.head?_eq_some_iff.mp h.2.2
  rw [count,z,Binary.body]
  cases vote a.x <;> simp [Nat.mul_add] <;> omega

theorem liveBit (h : a.active) : run a.seed a.date a.point=(!vote a.x) := by
  rw [point,date,a.sample,a.reached h,step,a.cold,a.sense h,Bool.true_xor]

theorem reduced (h : a.active) :
    a.early=2^a.k*(2*Binary.body a.tape+6+4*(a.scale*a.k)+2*Parity.weight a.u) := by
  have z := a.stamp h
  rw [Portal.stamp,age,Portal.dwell,←Nat.mul_add] at z
  have e : 2*Binary.body a.tape+6+4*(a.scale*a.k)+2*Parity.weight a.u=
      2*Binary.body a.tape+5+4*(a.scale*a.k)+1+2*Parity.weight a.u := by omega
  rw [early,pre,stride,index,Nat.pow_succ,Nat.mul_assoc,e,Nat.mul_add (2^a.k),
    Nat.mul_add (2^a.k) _ 1,Nat.mul_one,←z]
  omega

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Interval
