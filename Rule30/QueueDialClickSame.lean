import Rule30.QueueDialClickGate

/-! The four inputs are time translates of a single eastern half-line by two independent ordinary delays. Each early tick still identifies the generated word. -/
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

variable (a b : Device)

theorem sizes (p : a.P=b.P) (q : a.mask.length=b.mask.length) (k : a.k=b.k)
    (d : a.U=b.U) :
    a.period=b.period ∧ a.ticks=b.ticks ∧ a.pin=b.pin ∧ a.site=b.site ∧ a.half=b.half := by
  have z : a.level=b.level := by
    simp only [Device.level,Flare.Focus.orderOf,Device.rail,List.length_append,p,Weave.length,q]
  have m : a.period=b.period := by rw [a.power,b.power,z]
  have y : a.half=b.half := by rw [Device.half,Device.half,Device.index,Device.index,k,m]
  have t : a.ticks=b.ticks := by
    simp only [Device.ticks,Device.duration,Device.repeats,Device.scale,m,y,k,d]
  exact ⟨m,t,by rw [Device.pin,Device.pin,t],by rw [Device.site,Device.site,t],y⟩

theorem simultaneous (p : a.P=b.P) (q : a.mask=b.mask) (k : a.k=b.k)
    (d : a.U=b.U) (e : a.b=false) (f : a.c=false) :
    a.second=b.second ∧
      ∀t : Nat,∀i≥a.pin,frame a.seed (b.b.toNat+a.second*b.c.toNat+t) i=frame b.seed t i := by
  have z : a.ref=b.ref := by rw [Device.ref,Device.ref,Device.rail,Device.rail,p,q]
  have r : a.rank=b.rank := by rw [Device.rank,Device.rank,Device.index,Device.index,z,k]
  have s : a.edge=b.edge := by rw [Device.edge,Device.edge,r]
  have l : a.second=b.second := by
    unfold Device.second
    apply congrArg chose
    funext t
    rw [Device.localRay,Device.localRay,Device.ray,Device.ray,s,r,z]
  have j := (sizes a b p (congrArg List.length q) k d).2.2.1
  refine ⟨l,?_⟩
  intro t i v
  have m : a.offset+(b.b.toNat+a.second*b.c.toNat+t)=b.offset+t := by
    rw [Device.offset,Device.offset,l,s,e,f]
    simp only [Bool.toNat_false,Nat.mul_zero];omega
  rw [a.sweep _ _ v,b.sweep _ _ (by omega),r,j,z,m]

theorem distinct (f : a.active) (g : b.active) (r : a.half=b.half) (k : a.k=b.k)
    (u : a.U=b.U) (e : a.date=b.date) : a.tape=b.tape := by
  have h := a.reached f
  have j := b.reached g
  have l := Nat.lt_of_lt_of_le (a.before f) a.upper
  have v := Nat.lt_of_lt_of_le (b.before g) b.upper
  have d : a.count=b.count := by
    rcases Nat.lt_trichotomy a.count b.count with x|x|x
    · have y := Nat.mul_le_mul_left a.half x
      rw [Nat.mul_succ,r] at y
      rw [r] at h
      omega
    · exact x
    have y := Nat.mul_le_mul_left b.half x
    rw [Nat.mul_succ] at y
    rw [r] at h
    omega
  rw [Device.count,Device.count,Device.scale,Device.scale,k,u] at d
  exact Binary.injective _ _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
