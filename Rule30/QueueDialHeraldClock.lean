import Rule30.QueueDialHeraldCarry

/-! The physical date of any fixed echo uniquely determines the live tape at fixed command rank, period and scale. -/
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

theorem separates (a b : Device) (f : a.Valid) (g : b.Valid)
    (k : a.k=b.k) (p : a.period=b.period) (z : a.scale=b.scale)
    {n : Nat} (c : tick a n=tick b n) : a.tape=b.tape := by
  rw [tick,tick,←p,Factor.Device.delay,Factor.Device.delay,←k] at c
  have u : a.pre+a.launch=b.pre+b.launch := by
    have d := Nat.eq_of_mul_eq_mul_left (show 0<a.period from a.runner.positive) c
    omega
  have y := a.starts f
  have w := b.starts g
  have r : Portal.stamp a.scale a.k a.tape=Portal.stamp b.scale b.k b.tape := by
    rw [←y,←w,←a.initial,←b.initial];omega
  rw [Portal.stamp,Portal.stamp,←z,←k,age,age] at r
  have e := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a.k) (Nat.add_right_cancel r)
  exact Binary.injective _ _ (by omega)

theorem same (a b : Device) (p : a.P=b.P) (q : a.W.length=b.W.length)
    (v : a.x.length=b.x.length) (r : a.k=b.k) (d : a.U=b.U)
    (z : a.rate=b.rate) : a.period=b.period ∧ a.scale=b.scale := by
  have e : a.degree=b.degree := by
    rw [Factor.Device.degree,Factor.Device.degree,Flare.Focus.orderOf,Flare.Focus.orderOf,
      a.width b p q]
  constructor
  · rw [Factor.Device.period,Factor.Device.period,a.stride,b.stride,e,z]
  rw [Factor.Device.scale,Factor.Device.scale,Factor.Device.floor,Factor.Device.floor,d,v,r]

variable (a : Device)
def validAt (n t : Nat) :=
  ∃u,Portal.Route a.scale a.runner (shape (program a.P)) a.k u ∧
    t=a.period*(a.pre+(u+a.delay n))

theorem exactDate (h : a.Valid) (n t : Nat) :
    validAt a n t ↔ t=tick a n := by
  constructor
  · rintro ⟨u,f,z⟩
    have y := (Portal.route a.scale (p:=program a.P) (w:=input a.W) a.loaded rfl ..).mp f
    rw [z,y.2];rfl
  exact fun l => ⟨_,a.launched h,l⟩

theorem physical (h : a.Valid) (w : Word) :
    Portal.probe a.scale a.runner (raw (program a.P)).length
      (frame a.seed (a.period*(a.pre+a.launch))) a.k w=true ↔ w=a.tape := by
  rw [←a.visit,Factor.Device.launch,Portal.reading _ (p:=program a.P) (w:=input a.W)
    (c:=a.runner) rfl (a.current h)]
  exact and_iff_right rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Herald
