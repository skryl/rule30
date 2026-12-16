import Rule30.QueueDialIntervalPlan

/-! The tapped ray starts from the same value for either leading label. At the common receiver aperture it carries complemented parity. -/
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

theorem step (q : Clock) (k s n : Nat) :
    wave q k (s+2^(k+1)*n)=(wave q k s ^^ decide (n%2=1)) :=
  q.stride _ _ _

theorem whole (q : Clock) (k s n : Nat) :
    wave q k (s+2^(k+2)*n)=wave q k s := by
  rw [wave,wave,Clock.periodic _ _ _ _ _ (q.decrease _)]

namespace Device
variable (a : Device)

theorem cold : wave a.ref a.k (startAt a.ref a.k+a.b.toNat)=true := by
  have z := found a.ref a.k
  cases a.b
  · exact z.1
  exact z.2.1

theorem later : wave a.ref a.k (startAt a.ref a.k+a.b.toNat+1)=(!a.b) := by
  have z := found a.ref a.k
  cases a.b
  · exact z.2.1
  exact z.2.2

theorem first : a.seed a.pin=(!vote a.u) := by
  have v := a.sample 0
  rw [Nat.mul_zero,Int.natCast_zero,Int.add_zero,run,Nat.add_zero,start,
    Nat.add_right_comm,stride,index,step,a.cold,Bool.true_xor] at v
  rw [Portal.parity,Parity.odd]
  exact v

theorem late (h : a.active) :
    run a.seed a.ticks a.site=(!vote a.x) := by
  rw [←a.east,ticks,a.sample,duration,start,
    show ∀d c f b : Nat,d+c+f+(b+1)=d+f+1+c+b by intros;omega,
    whole,stride,index,step,a.later,h.1,ForwardLoom.Bobbin.Dispatch.parity,Portal.parity,Parity.odd]
  cases a.b <;> simp

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Interval
