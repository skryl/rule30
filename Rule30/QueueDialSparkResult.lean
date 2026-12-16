import Rule30.QueueDialSparkCompiled

/-! A generated contact on the mounted orbit and an exact account of all resumed ranks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Spark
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
open Ruler.Logic (delta step_delta)
open Flare.Copy (flip)
open Flare.Focus (aged location)
set_option Elab.async false

namespace Compiled
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "guard" => Portal.Compiled.guard
local notation "core" => ForwardLoom.B67.Parity.raw
local notation "half" => ForwardLoom.B67.Parity.unit
local notation "pay" => Track.Binary.payload
variable {n : Nat} (p : Weave.Counter.Program (Fin n)) (s : Two.Config (Fin n))


variable {h : Nat} {w : Word}

theorem generated (g : fits (half p) h w.length) (z : w.length%2=0) :
    let a := device p s h w
    a.seed a.pin=false ∧
      Portal.Route a.scale a.runner (shape (program a.P)) a.k a.launch ∧
      a.time a.launch<a.date ∧ a.date<a.ticks ∧ a.ticks<a.time a.next ∧
      frame (a.runner.row a.launch) (a.period*2^a.k) (a.runner.tap (a.k+1))=
        run a.seed a.date a.point ∧
      run a.seed a.date a.point=run a.seed a.ticks a.site ∧
      (run a.seed a.date a.point=false ↔ alarm p s h w) ∧
      (∀y : Row,(∀j>a.point,y j=run a.seed a.date j) →
        run y (a.ticks-a.date) a.site=y a.point) ∧
      (alarm p s h w → Welcome.Arrival a.seed (Welcome.arrival a.ticks 0)) ∧
      (¬alarm p s h w → Welcome.quiet a.seed) := by
  intro a
  have t : a.active := valid p s g z
  have l : Portal.Route a.scale a.runner (shape (program a.P)) a.k a.launch :=
    (a.routes ..).mpr ⟨a.current t.1,rfl⟩
  have d : alarm p s h w ↔ a.hears := by rw [alarm,installed];rfl
  rw [d]
  exact ⟨a.first,l,a.earliest,a.beforeCapture t,a.inside t,a.fromLaunch,(a.liveBit t).trans (a.late t).symm,
    by rw [a.liveBit t,(a.gate t).1];simp,a.arrives t,(a.gate t).2⟩

theorem continuation (g : fits (half p) h w.length) (z : w.length%2=0)
    (q : ¬alarm p s h w) (j n : Nat) :
    let a := device p s h w
    let k := Portal.Compiled.count p s h w+j
    atRank (pay p) a.W k=atRank (pay p) (Track.Binary.word p s) j ∧
    (Portal.Route a.scale a.runner (shape (program (pay p))) k n ↔
      live (program (pay p)) (Track.Binary.input p s) j ∧
      n=Portal.timing a.scale (program (pay p)) (input a.W) k) := by
  intro a k
  have v : ¬Portal.Compiled.alarm p s h w := by
    rw [Portal.Compiled.reports p s g z,←verdict p s g z]
    exact q
  have e : a.W=(guard p s h w).W := rfl
  rw [e]
  refine ⟨Portal.Compiled.continued p s g z v j,?_⟩
  have m := a.routes k n
  rw [show a.P=pay p from rfl,e] at m
  rw [←Portal.Compiled.active p s g z v j]
  exact m


private theorem lengths (a b : Device) (p : a.P=b.P) (q : a.W.length=b.W.length)
    (k : a.k=b.k) (d : a.U=b.U) :
    a.period=b.period ∧ a.half=b.half ∧ a.duration=b.duration := by
  have z : a.level=b.level := by
    simp only [Device.level,Flare.Focus.orderOf,Device.rail,List.length_append,p,Weave.length,q]
  have m : a.period=b.period := by rw [a.power,b.power,z]
  have y : a.half=b.half := by rw [Device.half,Device.half,Device.index,Device.index,k,m]
  exact ⟨m,y,by simp only [Device.duration,Device.repeats,Device.scale,k,d]⟩

theorem shifts (h : Nat) (u v : Word) (e : u.length=v.length) :
    let a := device p s h u
    let b := device p s h v
    a.period=b.period ∧ a.half=b.half ∧ a.duration=b.duration ∧
      a.ticks+Parity.weight v=b.ticks+Parity.weight u := by
  intro a b
  obtain ⟨q,k,d⟩ := Portal.Compiled.dimensions p s h u v e
  obtain ⟨m,y,z⟩ := lengths a b rfl q k d
  refine ⟨m,y,z,?_⟩
  rw [Device.ticks,Device.ticks,m,y,z,show a.x=u from rfl,show b.x=v from rfl]
  omega

end Compiled
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Spark
