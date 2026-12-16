import Rule30.QueueDialHeraldFault

/-! A source-selected contact date injectively records arbitrary data while the target appointment and schedule stay fixed. The diagnostic corruption results refer to the ordinary, unmodified dates. -/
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

theorem series (z : u.length%2=0) (g : fits (half p) h (labels u x).length) :
    let w := labels u x
    let a := device p s h w
    (alarm p s h w ↔ vote u=true) ∧
    (Weave.Stops (machine (pay p)).compile (false,a.W) ↔ alarm p s h w ∨
      Halts (Two.step p) (Two.stopped p) s) ∧
    (∀r t,validAt a r t ↔ t=tick a r) ∧
    (∀r,4*r≤a.U →
      a.period*(a.pre+a.launch)<tick a r ∧ tick a r<a.ticks ∧
      run a.seed (tick a r) (point a r)=vote u ∧
      (∀y : Row,(∀j>point a r,y j=run a.seed (tick a r) j) →
        run y (a.ticks-tick a r) a.site=y (point a r)) ∧
      run (edited a r) (a.ticks-tick a r) a.site=(!vote u) ∧
      ∀j,a.k+1≤j → live (program a.P) (input a.W) j →
        ∀m v,Portal.probe a.scale a.runner m (altered a r (instant a j)) j v=false) := by
  intro w a
  have f : a.Valid := Factor.Compiled.valid p s g (even z x)
  have e : a.x.length%2=0 := even z x
  have d : a.voltage=vote u := (a.value e).trans (ballot u x)
  refine ⟨(Factor.Compiled.report p s g e).trans ?_,Factor.Compiled.choice p s g e,
    exactDate a f,?_⟩
  · rw [ballot]
  intro r l
  have y := window a f l
  exact ⟨y.1,y.2,(sample a f e r).trans d,arrives a f e l,
    by rw [reversed a f l,d],disrupted a f l⟩

theorem commonGate (u v x y : Word) (a : u.length=v.length) (b : x.length=y.length) (h : Nat) :
    let A := device p s h (labels u x)
    let B := device p s h (labels v y)
    A.ticks=B.ticks ∧ A.site=B.site ∧ A.due=B.due ∧
      ∀j<A.site,run A.seed A.ticks j=run B.seed B.ticks j :=
  Factor.Compiled.common p s h _ _ (by rw [width,width,a,b])

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Herald
