import Rule30.QueueDialIntervalCompiled

/-! The early dates distinguish both the decision and every bit of the paired data. The full family shares one clock period and one later appointment. -/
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

open Herald (blocks labels)

theorem equalWeight (x : Word) : Parity.weight (false::blocks x)=2*x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b <;> simp [blocks,Parity.weight,Track.Timing.ones,List.filter_cons] at * <;> omega

theorem testBit (b : Bool) (x : Word) : vote (b::false::blocks x)=b := by
  rw [show b::false::blocks x=labels [b,false] x from rfl,Herald.ballot]
  cases b <;> rfl

namespace Compiled
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "guard" => Portal.Compiled.guard
local notation "core" => ForwardLoom.B67.Parity.raw
local notation "half" => ForwardLoom.B67.Parity.unit
local notation "pay" => Track.Binary.payload
variable {n : Nat} (p : Weave.Counter.Program (Fin n)) (s : Two.Config (Fin n))

variable {h : Nat} {u v : Word} {b c : Bool}

theorem separate (e : u.length=v.length) (g : fits (half p) h (2+4*u.length))
    (t : (device p s h b (false::blocks u)).date=(device p s h c (false::blocks v)).date) :
    b=c ∧ u=v := by
  let a := device p s h b (false::blocks u)
  let d := device p s h c (false::blocks v)
  have l : (false::blocks u).length=(false::blocks v).length := by
    rw [List.length_cons,List.length_cons,Herald.size,Herald.size,e]
  have f : fits (half p) h ((false::blocks u).length+1) := by
    rw [List.length_cons,Herald.size,show 4*u.length+1+1=2+4*u.length by omega]
    exact g
  have z : ((false::blocks u).length+1)%2=0 := by rw [List.length_cons,Herald.size];omega
  have y : a.active := valid p s b f z
  have j : d.active := valid p s c (l ▸ f) (l ▸ z)
  obtain ⟨_,k,q⟩ := Portal.Compiled.dimensions p s h (b::false::blocks u)
      (c::false::blocks v) (by simp [Herald.size,e])
  have m : Parity.weight a.u=Parity.weight d.u := by
    change Parity.weight (false::blocks u)=Parity.weight (false::blocks v)
    rw [equalWeight,equalWeight,e]
  have r := different a d y j (common p s h b c l).1 k q m t
  have bv : b=c := by
    have h1 : a.tape.head?=some (vote (b::false::blocks u)) := y.2.2
    have h2 : d.tape.head?=some (vote (c::false::blocks v)) := j.2.2
    rw [r,h2,testBit,testBit] at h1
    exact (Option.some.inj h1).symm
  subst c
  have m := Portal.Compiled.found (Portal.Compiled.marker p s)
  obtain ⟨o,_⟩ := List.getElem?_eq_some_iff.mp m
  exact ⟨rfl,Herald.distinct (ForwardLoom.B67.Parity.center p) [b,false] e f z o r⟩

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Interval
