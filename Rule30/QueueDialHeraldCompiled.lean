import Rule30.QueueDialHeraldClock

/-! For arbitrary compiled continuations, a data word modulates the actual launch date while preserving the program choice and every clock parameter. -/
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

namespace Compiled
local notation "guard" => Portal.Compiled.guard
local notation "core" => ForwardLoom.B67.Parity.raw
local notation "half" => ForwardLoom.B67.Parity.unit
local notation "pay" => Track.Binary.payload
variable {n : Nat} (p : Weave.Counter.Program (Fin n)) (s : Two.Config (Fin n))

local notation "device" => Factor.Compiled.device
local notation "alarm" => Factor.Compiled.alarm
variable {h : Nat} {u x y : Word}

theorem rates (h : Nat) (u : Word) (e : x.length=y.length) :
    let a := device p s h (labels u x)
    let b := device p s h (labels u y)
    a.period=b.period ∧ a.scale=b.scale ∧ a.k=b.k ∧ a.ticks=b.ticks ∧
    a.site=b.site ∧ a.due=b.due := by
  intro a b
  have l : (labels u x).length=(labels u y).length := by rw [width,width,e]
  obtain ⟨q,r,d⟩ := Portal.Compiled.dimensions p s h _ _ l
  have v : a.k=b.k := r
  have z : a.rate=b.rate := by
    change Factor.product a.k (labels u x).length (labels u x)=Factor.product b.k (labels u y).length (labels u y)
    rw [l,v,multiplier _ _ _ _ _ e]
  obtain ⟨c,f⟩ := same a b rfl q l r d z
  obtain ⟨j,t,o,_⟩ := Factor.Compiled.common p s h _ _ l
  exact ⟨c,f,v,j,t,o⟩

theorem even (z : u.length%2=0) (x : Word) :
    (labels u x).length%2=0 := by rw [width];omega

theorem injective (e : x.length=y.length) (z : u.length%2=0)
    (g : fits (half p) h (labels u x).length) (r : Nat)
    (t : tick (device p s h (labels u x)) r=tick (device p s h (labels u y)) r) :
    x=y := by
  have l : (labels u x).length=(labels u y).length := by rw [width,width,e]
  have f : fits (half p) h (labels u y).length := l ▸ g
  obtain ⟨d,b,k,_⟩ := rates p s h u e
  have v := separates _ _ (Factor.Compiled.valid p s g (even z x))
      (Factor.Compiled.valid p s f (even z y)) k d b t
  have m := Portal.Compiled.found (Portal.Compiled.marker p s)
  obtain ⟨j,_⟩ := List.getElem?_eq_some_iff.mp m
  exact distinct (ForwardLoom.B67.Parity.center p) u e g (even z x) j v

theorem collision (e : x.length=y.length) (z : u.length%2=0)
    (g : fits (half p) h (labels u x).length) {r t : Nat}
    (a : validAt (device p s h (labels u x)) r t)
    (b : validAt (device p s h (labels u y)) r t) : x=y := by
  have f : fits (half p) h (labels u y).length := by rw [width,←e,←width];exact g
  rw [exactDate _ (Factor.Compiled.valid p s g (even z x))] at a
  rw [exactDate _ (Factor.Compiled.valid p s f (even z y))] at b
  exact injective p s e z g r (a.symm.trans b)

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Herald
