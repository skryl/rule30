import Rule30.QueueDialClickRise

/-! The generated command supplies a literal raw bit via the shared moving ray. A quiet orbit continues the same compiled two-counter machine on the same runner. -/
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

theorem generated (b c : Bool) (g : fits (half p) h (width x)) :
    let a := device p s h b c x
    a.seed a.pin=false ∧
      Portal.Route a.scale a.runner (shape (program a.P)) a.k a.launch ∧
      a.time a.launch<a.date ∧ a.date<a.ticks ∧ a.ticks<a.time a.next ∧
      frame (a.runner.row a.launch) (a.period*2^a.k) (a.runner.tap (a.k+1))=
        run a.seed a.date a.point ∧
      run a.seed a.date a.point=run a.seed a.ticks a.site ∧
      (run a.seed a.date a.point=false ↔ alarm p s h b c x) ∧
      (∀y : Row,(∀j>a.point,y j=run a.seed a.date j) →
        run y (a.ticks-a.date) a.site=y a.point) ∧
      (alarm p s h b c x → Welcome.Arrival a.seed (Welcome.arrival a.ticks 0)) ∧
      (¬alarm p s h b c x → Welcome.quiet a.seed) := by
  intro a
  have t : a.active := valid p s b c g
  have l : Portal.Route a.scale a.runner (shape (program a.P)) a.k a.launch :=
    (a.routes t ..).mpr ⟨a.current t.2.1,rfl⟩
  have d : alarm p s h b c x ↔ a.hears := by rw [alarm,installed];rfl
  rw [d]
  exact ⟨a.first t,l,a.earliest,a.gap t,a.inside t,a.fromLaunch,(a.liveBit t).trans (a.late t).symm,
    by rw [a.liveBit t,(a.gate t).1];simp,a.arrives t,(a.gate t).2⟩

theorem continuation (b c : Bool) (g : fits (half p) h (width x))
    (q : ¬alarm p s h b c x) (j n : Nat) :
    let a := device p s h b c x
    let k := Portal.Compiled.count p s h (ballot b c x)+j
    atRank (pay p) a.W k=atRank (pay p) (Track.Binary.word p s) j ∧
    (Portal.Route a.scale a.runner (shape (program (pay p))) k n ↔
      live (program (pay p)) (Track.Binary.input p s) j ∧
      n=Portal.timing a.scale (program (pay p)) (input a.W) k) := by
  intro a k
  have v : ¬Portal.Compiled.alarm p s h (ballot b c x) := by
    rw [Portal.Compiled.reports p s (room p b c g) (even ..),voteEq,←verdict p s b c g]
    exact q
  have e : a.W=(guard p s h (ballot b c x)).W := rfl
  rw [e]
  refine ⟨Portal.Compiled.continued p s (room p b c g) (even ..) v j,?_⟩
  have m := a.routes (valid p s b c g) k n
  rw [show a.P=pay p from rfl,e] at m
  rw [←Portal.Compiled.active p s (room p b c g) (even ..) v j]
  exact m

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
