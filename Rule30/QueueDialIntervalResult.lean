import Rule30.QueueDialIntervalData

/-! The early read and late gate are inside one generated command. A quiet orbit continues the same compiled two-counter machine on the same runner. -/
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

namespace Compiled
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "guard" => Portal.Compiled.guard
local notation "core" => ForwardLoom.B67.Parity.raw
local notation "half" => ForwardLoom.B67.Parity.unit
local notation "pay" => Track.Binary.payload
variable {n : Nat} (p : Weave.Counter.Program (Fin n)) (s : Two.Config (Fin n))

variable {h : Nat} {u v : Word} {b c : Bool}

theorem generated (b : Bool) (g : fits (half p) h (u.length+1)) (z : (u.length+1)%2=0) :
    let a := device p s h b u
    Portal.Route a.scale a.runner (shape (program a.P)) a.k a.launch ∧
      a.period*(a.pre+a.launch)<a.date ∧ a.date<a.ticks ∧
      a.ticks<a.period*(a.pre+a.next) ∧
      frame (a.runner.row a.launch) (a.period*2^a.k) (a.runner.tap (a.k+1))=
        run a.seed a.date a.point ∧
      run a.seed a.date a.point=run a.seed a.ticks a.site ∧
      (run a.seed a.date a.point=false ↔ alarm p s h b u) ∧
      (∀y : Row,(∀j>a.point,y j=run a.seed a.date j) →
        run y (a.ticks-a.date) a.site=y a.point) ∧
      (alarm p s h b u → Welcome.Arrival a.seed (Welcome.arrival a.ticks 0)) ∧
      (¬alarm p s h b u → Welcome.quiet a.seed) := by
  intro a
  have t : a.active := valid p s b g z
  have l : Portal.Route a.scale a.runner (shape (program a.P)) a.k a.launch :=
    (a.routes ..).mpr ⟨a.current t.2,rfl⟩
  have d : alarm p s h b u ↔ a.hears := by rw [alarm,installed];rfl
  obtain ⟨e,r,y⟩ := a.timing t
  rw [d]
  exact ⟨l,e,r,y,a.fromLaunch,(a.liveBit t).trans (a.late t).symm,
    by rw [a.liveBit t,(a.gate t).1];simp,a.arrives t,(a.gate t).2⟩

theorem continuation (b : Bool) (g : fits (half p) h (u.length+1)) (z : (u.length+1)%2=0)
    (q : ¬alarm p s h b u) (j t : Nat) :
    let a := device p s h b u
    let r := Portal.Compiled.count p s h (b::u)+j
    atRank (pay p) a.W r=atRank (pay p) (Track.Binary.word p s) j ∧
    (Portal.Route a.scale a.runner (shape (program (pay p))) r t ↔
      live (program (pay p)) (Track.Binary.input p s) j ∧
      t=Portal.timing a.scale (program (pay p)) (input a.W) r) := by
  intro a r
  have v : ¬Portal.Compiled.alarm p s h (b::u) := by
    rw [Portal.Compiled.reports p s (w:=b::u) g z,←verdict p s b g z]
    exact q
  have e : a.W=(guard p s h (b::u)).W := rfl
  rw [e]
  refine ⟨Portal.Compiled.continued p s (w:=b::u) g z v j,?_⟩
  have m := a.routes r t
  rw [show a.P=pay p from rfl,e] at m
  rw [←Portal.Compiled.active p s (w:=b::u) g z v j]
  exact m

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Interval
