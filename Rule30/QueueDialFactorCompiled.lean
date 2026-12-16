import Rule30.QueueDialFactorReport

/-! All labels of one even width face the same opportunity on every compiled continuation. The clock rate and the input rail may differ. -/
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

def device (h : Nat) (w : Word) : Device := ⟨Portal.Compiled.guard p s h w⟩
def row (h : Nat) (w : Word) := (code (device p s h)).row w
def alarm (h : Nat) (w : Word) := ∃t,QueueVeto.FuseLine.pulse (row p s h w) 0 t

variable {h : Nat} {w : Word}

theorem installed (h : Nat) (w : Word) : row p s h w=(device p s h w).seed :=
  encoded _ _

theorem valid (g : fits (half p) h w.length) (z : w.length%2=0) :
    (device p s h w).Valid := Portal.Compiled.valid p s g z

theorem report (g : fits (half p) h w.length) (z : w.length%2=0) :
    alarm p s h w ↔ vote w=true := by
  rw [alarm,installed]
  exact Device.physical _ (valid p s g z) z

theorem common (h : Nat) (u v : Word) (l : u.length=v.length) :
    let a := device p s h u
    let b := device p s h v
    a.ticks=b.ticks ∧ a.site=b.site ∧ a.due=b.due ∧
      ∀i<a.site,run a.seed a.ticks i=run b.seed b.ticks i := by
  intro a b
  obtain ⟨x,y,r⟩ := Portal.Compiled.dimensions p s h u v l
  have t : a.ticks=b.ticks := a.sameTime b rfl x l y r
  exact ⟨t,by rw [Device.site,Device.site,t],by rw [Device.due,Device.due,t],a.agreement b t⟩

theorem choice (g : fits (half p) h w.length) (z : w.length%2=0) :
    Weave.Stops (machine (pay p)).compile (false,(device p s h w).W) ↔
      alarm p s h w ∨ Halts (Two.step p) (Two.stopped p) s := by
  rw [report p s g z,←Portal.Compiled.reports p s g z]
  exact Portal.Compiled.choice p s g z

theorem sound (g : fits (half p) h w.length) (z : w.length%2=0)
    (d : alarm p s h w) :
    Weave.Stops (machine (pay p)).compile (false,(device p s h w).W) :=
  (choice p s g z).mpr (Or.inl d)

theorem missed (g : fits (half p) h w.length) (z : w.length%2=0)
    (q : ¬alarm p s h w) :
    Weave.Stops (machine (pay p)).compile (false,(device p s h w).W) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (choice p s g z).trans (or_iff_right q)

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
