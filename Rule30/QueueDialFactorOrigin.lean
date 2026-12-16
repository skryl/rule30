import Rule30.QueueDialFactorCompiled

/-! The prepared eastern target needs only a short reference phase. Its entire ray can be constructed before taking even one complete scaled clock step. -/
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


namespace Device
variable (a : Device)

open Quick.Seven.Library.Steer.Back (repair)

def localPlate : Row := fun i =>
  if i<a.site then Flare.bit (124+(i-a.site))
  else a.ref.row (a.rate-1) (i-↑a.ticks+a.shift)

def build := repair a.raw a.ticks (a.site-1) a.localPlate

theorem short : a.ref.P*(a.rate-1)<a.period := by
  have y := a.oddRate
  exact Nat.mul_lt_mul_of_pos_left (by omega) a.ref.positive

theorem before (e : a.x.length%2=0) : a.localPlate=a.plate := by
  funext i
  rw [localPlate,plate]
  split
  · rfl
  rename_i l
  obtain ⟨t,z,c⟩ := a.aligned e
  obtain ⟨r,d,b⟩ := remainder a.k a.x.length a.x
  change a.rate=1+half a.k*r at d
  have y : a.rate-1=half a.k*r := by omega
  let j := i-↑a.ticks
  have v : a.pin≤j := by unfold j pin;omega
  have f := a.absolute a.duration j v
  rw [frame,a.synchronized,show j+↑a.ticks=i by unfold j;omega,z,Nat.mul_left_comm] at f
  have u := congrFun a.prepared.1 i
  rw [plate,if_neg l] at u
  rw [←u,f,y]
  rcases (show a.pin=j ∨ a.pin<j by omega) with h|h
  · change a.ref.row _ (j+a.shift)=_
    rw [←h,show a.pin+a.shift=a.ref.tap (a.k+1) by unfold shift;omega,ref,pulse,pulse,
      weighted _ _ a.oddRate,c,b]
  have x : a.ref.tap (a.k+1)<j+a.shift := by unfold shift;omega
  change a.ref.row _ (j+a.shift)=_
  rw [half,←Nat.zero_add (2^(a.k+1)*r),Clock.periodic _ _ _ _ _ x,
    ←Nat.zero_add (2^(a.k+1)*(a.rate*t)),Clock.periodic _ _ _ _ _ x]

theorem buildEq (e : a.x.length%2=0) : a.build=a.seed := by
  rw [build,a.before e];rfl

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
