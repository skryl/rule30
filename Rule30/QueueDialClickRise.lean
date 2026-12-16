import Rule30.QueueDialClickGrid

/-! The switches are physically distinguishable by their first rise. Seven ordinary ticks already expose their parity on the moving ray, before the selected generated voltage. -/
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

namespace Device
variable (a : Device)
def lead := 8-(a.b.toNat+a.second*a.c.toNat)

theorem firstRise (h : a.active) :
    (∀t<a.lead,run a.seed t (a.pin+↑t)=false) ∧
    run a.seed a.lead (a.pin+↑a.lead)=true ∧
    run a.seed 7 (a.pin+7)=a.verdict := by
  have f := a.far h
  have r := a.before h
  have e : a.offset+a.lead=a.edge := by unfold offset at r;unfold lead offset;omega
  refine ⟨?_,?_,?_⟩
  · intro t l
    rw [a.sample]
    exact a.blank _ (by omega)
  · rw [a.sample,e]
    exact (a.contact h).1
  exact (a.sample 7).trans (a.xorGate h)

end Device

namespace Compiled
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "guard" => Portal.Compiled.guard
local notation "core" => ForwardLoom.B67.Parity.raw
local notation "half" => ForwardLoom.B67.Parity.unit
local notation "pay" => Track.Binary.payload
variable {n : Nat} (p : Weave.Counter.Program (Fin n)) (s : Two.Config (Fin n))

open Herald (blocks labels)
variable {h : Nat} {x y : Word} {b c r t : Bool}

private theorem timing {i j : Nat} {p : Int} {x : Row}
    (a : ∀t<i,run x t (p+↑t)=false) (b : run x i (p+↑i)=true)
    (c : ∀t<j,run x t (p+↑t)=false) (d : run x j (p+↑j)=true) : i=j := by
  rcases Nat.lt_trichotomy i j with z|z|z
  · rw [c _ z] at b;contradiction
  · exact z
  rw [a _ z] at d;contradiction

private theorem pair (b c r t : Bool) (n : Nat) (m : 2≤n ∧ n≤5)
    (f : 8-(b.toNat+n*c.toNat)=8-(r.toNat+n*t.toNat)) : b=r ∧ c=t := by
  cases b <;> cases c <;> cases r <;> cases t <;>
    simp only [Bool.toNat_true,Bool.toNat_false,Nat.mul_one,Nat.mul_zero] at f <;>
    first | exact ⟨rfl,rfl⟩ | exfalso;omega

theorem distinguish (b c r t : Bool) (g : fits (half p) h (width x))
    (e : row p s h b c x=row p s h r t x) : b=r ∧ c=t := by
  let a := device p s h b c x
  let d := device p s h r t x
  have z : a.pin=d.pin := (common p s h b c r t (x:=x) rfl).2.2.1
  have l : a.second=d.second :=
    ((adjacent p s h x b c).2.2.1).symm.trans (adjacent p s h x r t).2.2.1
  have u : a.seed=d.seed := by rw [installed,installed] at e;exact e
  have y := a.firstRise (valid p s b c g)
  have j := d.firstRise (valid p s r t g)
  rw [u,z] at y
  have f : a.lead=d.lead := timing y.1 y.2.1 j.1 j.2.1
  change 8-(b.toNat+a.second*c.toNat)=8-(r.toNat+d.second*t.toNat) at f
  rw [l] at f
  exact pair b c r t d.second d.limits f

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
