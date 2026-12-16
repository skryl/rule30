import Rule30.QueueDialFactorResult

/-! Equal-weight four-letter blocks pass arbitrary data through the two sweeps without modifying the verdict or clock stride. -/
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

def blocks : Word → Word
  | [] => []
  | b::w => b::b::(!b)::(!b)::blocks w

def labels (u x : Word) := u++blocks x

theorem size (x : Word) : (blocks x).length=4*x.length := by
  induction x <;> simp only [blocks,List.length_cons,List.length_nil,Nat.mul_succ,Nat.mul_zero] <;> omega

theorem width (u x : Word) : (labels u x).length=u.length+4*x.length := by
  rw [labels,List.length_append,size]

theorem ballot (u x : Word) : vote (labels u x)=vote u := by
  have d : vote (blocks x)=false := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      cases b <;> simp [blocks,ForwardLoom.Bobbin.Dispatch.parity,ih]
  induction u with
  | nil => exact d
  | cons b u ih =>
    rw [labels,List.cons_append,←labels,ForwardLoom.Bobbin.Dispatch.parity,
      ForwardLoom.Bobbin.Dispatch.parity,ih]

theorem multiplier (k n : Nat) (u x y : Word) (g : x.length=y.length) :
    Factor.product k n (labels u x)=Factor.product k n (labels u y) := by
  have h : Factor.product k n (blocks x)=Factor.product k n (blocks y) := by
    induction x generalizing y with
    | nil => rw [List.eq_nil_of_length_eq_zero g.symm]
    | cons b x ih =>
      cases y with
      | nil => simp at g
      | cons c y =>
        rw [List.length_cons,List.length_cons] at g
        cases b <;> cases c <;> simp only [blocks,Factor.product,ih _ (Nat.succ.inj g),
          Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] <;> ac_rfl
  induction u with
  | nil => exact h
  | cons b u ih =>
    rw [labels,labels,List.cons_append,List.cons_append,←labels,←labels,
      Factor.product,Factor.product,ih]

theorem reflected (x : Word) : mirror (blocks x)=blocks (mirror x) := by
  induction x <;> simp only [blocks,mirror,List.map_nil,List.map_cons] at * <;> simp_all

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Herald
