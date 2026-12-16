import Rule30.QueueDialFactorOrigin

/-! The physical clock that generated the contact also executes the entire silent continuation without a restart. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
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


namespace Compiled
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "guard" => Portal.Compiled.guard
local notation "core" => ForwardLoom.B67.Parity.raw
local notation "half" => ForwardLoom.B67.Parity.unit
local notation "pay" => Track.Binary.payload
variable {n : Nat} (p : Weave.Counter.Program (Fin n)) (s : Two.Config (Fin n))

variable {h : Nat} {w : Word}

theorem active (g : fits (half p) h w.length) (z : w.length%2=0) :
    let a := device p s h w
    Portal.Route a.scale a.runner (shape (program a.P)) a.k a.launch ∧
      a.period*(a.pre+a.launch)<a.ticks ∧ a.ticks<a.period*(a.pre+a.next) ∧
      (∃q,a.duration=a.pre+(a.launch+a.delay q)) ∧
      (∀q,a.echo q=a.voltage) ∧ (a.voltage=true ↔ alarm p s h w) := by
  intro a
  have y : a.Valid := valid p s g z
  have d : a.x.length%2=0 := z
  have v : a.voltage=vote w := a.value d
  exact ⟨a.launched y,(a.realTime y).1,(a.realTime y).2,a.alignedEcho y d,
    a.contact y d,by rw [v,report p s g z]⟩

theorem quiet (g : fits (half p) h w.length) (z : w.length%2=0)
    (q : ¬alarm p s h w) : ¬Portal.Compiled.alarm p s h w := by
  rw [Portal.Compiled.reports p s g z,←report p s g z]
  exact q

theorem continued (g : fits (half p) h w.length) (z : w.length%2=0)
    (q : ¬alarm p s h w) (j : Nat) :
    atRank (pay p) (device p s h w).W (Portal.Compiled.count p s h w+j)=
      atRank (pay p) (Track.Binary.word p s) j :=
  Portal.Compiled.continued p s g z (quiet p s g z q) j

theorem routeAfter (g : fits (half p) h w.length) (z : w.length%2=0)
    (q : ¬alarm p s h w) (j t : Nat) :
    let a := device p s h w
    Portal.Route a.scale a.runner (shape (program (pay p))) (Portal.Compiled.count p s h w+j) t ↔
      live (program (pay p)) (Track.Binary.input p s) j ∧
      t=Portal.timing a.scale (program (pay p)) (input a.W) (Portal.Compiled.count p s h w+j) := by
  intro a
  have f (b : Device) (k : Nat) :
      Portal.Route b.scale b.runner (shape (program b.P)) k t ↔
      live (program b.P) (input b.W) k ∧ t=Portal.timing b.scale (program b.P) (input b.W) k :=
    Portal.route _ (p:=program b.P) (w:=input b.W) b.loaded rfl _ _
  have y := f a (Portal.Compiled.count p s h w+j)
  have eq : a.P=pay p := rfl
  rw [eq] at y
  rw [←Portal.Compiled.active p s g z (quiet p s g z q) j]
  exact y

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
