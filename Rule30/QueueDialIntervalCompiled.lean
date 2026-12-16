import Rule30.QueueDialIntervalCommon

/-! The full family of even nonempty ballots with arbitrary two-counter continuations. The eastern rail is the genuine source with its leading label cleared. -/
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

def device (h : Nat) (b : Bool) (u : Word) : Device :=
  ⟨guard p s h (b::u),b,u,(guard p s h (false::u)).W⟩
def row (h : Nat) (b : Bool) (u : Word) := (code (device p s h b)).row u
def alarm (h : Nat) (b : Bool) (u : Word) := Welcome.seen (row p s h b u)

theorem installed (h : Nat) (b : Bool) (u : Word) : row p s h b u=(device p s h b u).seed :=
  encoded _ _

theorem valid (b : Bool) (g : fits (half p) h (u.length+1)) (z : (u.length+1)%2=0) :
    (device p s h b u).active :=
  ⟨rfl,Portal.Compiled.valid p s (w:=b::u) g z⟩

theorem common (h : Nat) (b c : Bool) (e : u.length=v.length) :
    let a := device p s h b u
    let d := device p s h c v
    a.period=d.period ∧ a.ticks=d.ticks ∧ a.pin=d.pin ∧ a.site=d.site ∧
    ∀i<a.site,run a.seed a.ticks i=run d.seed d.ticks i := by
  intro a d
  obtain ⟨_,k,t⟩ := Portal.Compiled.dimensions p s h (b::u) (c::v) (by simp [e])
  have l := (Portal.Compiled.dimensions p s h (false::u) (false::v) (by simp [e])).1
  obtain ⟨r,j,m,x⟩ := sizes a d rfl l k t
  exact ⟨r,j,m,x,a.west d j⟩

theorem adjacent (h : Nat) (u : Word) :
    let a := device p s h false u
    let d := device p s h true u
    a.seed a.pin=d.seed d.pin ∧ ∀i≥a.pin,frame a.seed a.period i=d.seed i := by
  intro a d
  obtain ⟨_,k,t⟩ := Portal.Compiled.dimensions p s h (false::u) (true::u) rfl
  exact neighbor a d rfl rfl k t rfl rfl rfl

theorem verdict (b : Bool) (g : fits (half p) h (u.length+1)) (z : (u.length+1)%2=0) :
    alarm p s h b u ↔ vote (b::u)=true := by
  rw [alarm,installed]
  exact ((device p s h b u).gate (valid p s b g z)).1

theorem choice (b : Bool) (g : fits (half p) h (u.length+1)) (z : (u.length+1)%2=0) :
    Weave.Stops (machine (pay p)).compile (false,(device p s h b u).W) ↔
      alarm p s h b u ∨ Halts (Two.step p) (Two.stopped p) s := by
  rw [verdict p s b g z,←Portal.Compiled.reports p s (w:=b::u) g z]
  exact Portal.Compiled.choice p s (w:=b::u) g z

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Interval
