import Rule30.QueueDialIntervalCode

/-! Equal label widths suffice for the period and gate appointment to agree. No product calibration or division by an execution age is needed. -/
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

variable (a b : Device)

theorem sizes (p : a.P=b.P) (q : a.mask.length=b.mask.length) (k : a.k=b.k)
    (d : a.U=b.U) :
    a.period=b.period ∧ a.ticks=b.ticks ∧ a.pin=b.pin ∧ a.site=b.site := by
  have z : a.level=b.level := by
    simp only [Device.level,Flare.Focus.orderOf,Device.rail,List.length_append,p,Weave.length,q]
  have m : a.period=b.period := by rw [a.power,b.power,z]
  have t : a.ticks=b.ticks := by
    rw [Device.ticks,Device.ticks,m,Device.duration,Device.duration,Device.scale,Device.scale,k,d]
  exact ⟨m,t,by rw [Device.pin,Device.pin,t],by rw [Device.site,Device.site,t]⟩

theorem neighbor (p : a.P=b.P) (q : a.mask=b.mask) (k : a.k=b.k)
    (d : a.U=b.U) (x : a.u=b.u) (u : a.b=false) (v : b.b=true) :
    a.seed a.pin=b.seed b.pin ∧ ∀i≥a.pin,frame a.seed a.period i=b.seed i := by
  have z : a.ref=b.ref := by rw [Device.ref,Device.ref,Device.rail,Device.rail,p,q]
  have e : a.index=b.index := by rw [Device.index,Device.index,k]
  have l : a.start+1=b.start := by
    rw [Device.start,Device.start,Device.stride,Device.stride,z,k,e,x,u,v];rfl
  exact ⟨by rw [a.first,b.first,x],shift a b z e (sizes a b p (congrArg List.length q) k d).2.1 l⟩

theorem different (f : a.active) (g : b.active) (p : a.period=b.period)
    (k : a.k=b.k) (q : a.U=b.U) (t : Parity.weight a.u=Parity.weight b.u)
    (e : a.date=b.date) : a.tape=b.tape := by
  rw [Device.date,Device.date,←p] at e
  have d := Nat.eq_of_mul_eq_mul_left a.ref.positive e
  rw [a.reduced f,b.reduced g,Device.scale,Device.scale,k,q,t] at d
  have z := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b.k) d
  exact Binary.injective _ _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Interval
