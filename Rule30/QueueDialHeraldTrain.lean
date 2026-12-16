import Rule30.QueueDialHeraldTape

/-! Before the fixed gate, an entire train of ordinary early echoes lies inside the generated command. Its first echo is the live head one tap stride after the launch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Herald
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

open ForwardLoom.B67.Parity (leaves tile stride cost choose)
open Portal (mirror generated gated prepared rank)
local notation "pulse" => ForwardLoom.B67.Parity.Pulse
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "zeros" => Track.Z
local notation "chooseBit" => ForwardLoom.B67.Parity.code
open Factor (Device)

variable (a : Device)
def tick (n : Nat) := a.period*(a.pre+(a.launch+a.delay n))
def point (n : Nat) := a.pin+↑(tick a n)

theorem window (h : a.Valid) {n : Nat} (l : 4*n≤a.U) :
    a.period*(a.pre+a.launch)<tick a n ∧ tick a n<a.ticks := by
  have t : 0<a.period := a.runner.positive
  constructor
  · apply Nat.mul_lt_mul_of_pos_left _ t
    have y : 0<a.delay n := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_add_right _ _)
    omega
  rw [tick,←a.synchronized]
  apply Nat.mul_lt_mul_of_pos_left _ t
  have r := a.bounded.1
  have d := a.total
  have x := a.starts h
  have b := a.small h
  have p := a.initial
  have u : a.U≤a.scale := Nat.le_mul_of_pos_left _ a.floorPos
  have k := Nat.two_pow_pos a.k
  have g := a.quotaBound
  have o : a.floor≤2^a.k*(a.scale/2) := by
    have e : 2*a.floor≤a.scale := by
      rw [Factor.Device.scale,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_trans (by omega : a.floor≤a.scale/2) (Nat.le_mul_of_pos_left _ k)
  have y : 2^a.k*(2*Binary.body a.tape+5+(1+4*n)+a.scale/2)<2^a.k*(4*a.scale) :=
      Nat.mul_lt_mul_of_pos_left (by omega) k
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add (2^a.k) 1,Nat.mul_one] at y
  rw [Portal.stamp,age,Portal.dwell,Nat.mul_left_comm (2^a.k) 4] at x
  rw [Nat.mul_succ,Nat.mul_add 4,Nat.mul_add,Nat.mul_left_comm (2^a.k) 4,Nat.mul_left_comm (2^a.k) 4] at d
  rw [Nat.mul_left_comm (2^a.k) 4 a.scale] at y
  rw [Factor.Device.delay,Nat.pow_add,show 2^2=4 from rfl,Nat.mul_assoc _ 4]
  omega

theorem sample (h : a.Valid) (e : a.x.length%2=0) (n : Nat) :
    run a.seed (tick a n) (point a n)=a.voltage := by
  have z := a.contact h e n
  unfold Factor.Device.echo at z
  change frame _ (a.runner.P*a.delay n) _=_ at z
  rw [←Clock.add,a.visit,a.tap] at z
  exact z

theorem spaced {i j : Nat} (e : i<j) : tick a i<tick a j := by
  have t : 0<a.period := a.runner.positive
  have z := Nat.mul_lt_mul_of_pos_left e (Nat.two_pow_pos (a.k+2))
  apply Nat.mul_lt_mul_of_pos_left _ t
  unfold Factor.Device.delay
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Herald
