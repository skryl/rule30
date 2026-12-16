import Rule30.QueueDialClickCompiled

/-! One late appointment serves every pair of switches and every word at each width. The early date is injective on the data at fixed switches. -/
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

namespace Compiled
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "guard" => Portal.Compiled.guard
local notation "core" => ForwardLoom.B67.Parity.raw
local notation "half" => ForwardLoom.B67.Parity.unit
local notation "pay" => Track.Binary.payload
variable {n : Nat} (p : Weave.Counter.Program (Fin n)) (s : Two.Config (Fin n))

open Herald (blocks labels)
variable {h : Nat} {x y : Word} {b c r t : Bool}

theorem dimensions (h : Nat) (b c r t : Bool) (e : x.length=y.length) :
    let a := device p s h b c x
    let d := device p s h r t y
    a.mask.length=d.mask.length ∧ a.k=d.k ∧ a.U=d.U := by
  have m := Portal.Compiled.dimensions p s h (ballot b c x) (ballot r t y)
    (by rw [length,length,width,width,e])
  have z := Portal.Compiled.dimensions p s h (ballot false false x) (ballot false false y)
    (by rw [length,length,width,width,e])
  exact ⟨z.1,m.2⟩

theorem common (h : Nat) (b c r t : Bool) (e : x.length=y.length) :
    let a := device p s h b c x
    let d := device p s h r t y
    a.period=d.period ∧ a.ticks=d.ticks ∧ a.pin=d.pin ∧ a.site=d.site ∧
    a.half=d.half ∧ ∀i<a.site,run a.seed a.ticks i=run d.seed d.ticks i := by
  intro a d
  obtain ⟨q,k,u⟩ := dimensions p s h b c r t e
  obtain ⟨z,w,j,m,g⟩ := sizes a d rfl q k u
  exact ⟨z,w,j,m,g,a.west d w⟩

theorem adjacent (h : Nat) (x : Word) (b c : Bool) :
    let a := device p s h false false x
    let d := device p s h b c x
    2≤a.second ∧ a.second≤5 ∧ a.second=d.second ∧
      ∀t : Nat,∀i≥a.pin,frame a.seed (b.toNat+a.second*c.toNat+t) i=frame d.seed t i := by
  intro a d
  obtain ⟨_,k,u⟩ := dimensions p s h false false b c (x:=x) rfl
  exact ⟨a.limits.1,a.limits.2,simultaneous a d rfl rfl k u rfl rfl⟩

theorem separate (b c : Bool) (e : x.length=y.length) (g : fits (half p) h (width x))
    (t : (device p s h b c x).date=(device p s h b c y).date) : x=y := by
  let a := device p s h b c x
  let d := device p s h b c y
  have f : fits (half p) h (width y) := by rw [width,←e];exact g
  have z := (common p s h b c b c e).2.2.2.2.1
  obtain ⟨_,k,u⟩ := dimensions p s h b c b c e
  have m := Portal.Compiled.found (Portal.Compiled.marker p s)
  obtain ⟨o,_⟩ := List.getElem?_eq_some_iff.mp m
  have v := distinct a d (valid p s b c g) (valid p s b c f) z k u t
  exact Herald.distinct (ForwardLoom.B67.Parity.center p) [b,c] e (room p b c g) (even b c x) o v

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
