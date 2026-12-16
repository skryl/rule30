import Rule30.QueueDialSparkEarly

/-! The contact lies strictly inside the same generated command. Every alternative launch value is transmitted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Spark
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
open Ruler.Logic (delta step_delta)
open Flare.Copy (flip)
open Flare.Focus (aged location)
set_option Elab.async false
namespace Device
variable (a : Device)

theorem halfPos : 0<a.half := Nat.mul_pos a.ref.positive (Nat.two_pow_pos _)

theorem inside (h : a.active) : a.ticks<a.time a.next := by
  have w : a.epoch+a.next=Portal.stamp a.scale (a.k+1)
      (atRank a.P a.W (a.k+1)).tape := Portal.reaches _ (c:=a.runner) rfl (a.moving h.1)
  have d : a.duration+2^a.index*5≤a.epoch+a.next := by
    rw [w,Portal.stamp,age,Portal.dwell,duration,index,repeats,
      show a.k+2=a.k+1+1 from rfl,Nat.pow_succ _ (a.k+1),Nat.mul_assoc]
    have g := Nat.mul_le_mul_left (2^(a.k+1))
      (show 2*(a.scale*(a.k+1))+5≤2*Binary.body (atRank a.P a.W (a.k+1)).tape+5+
        4*(a.scale*(a.k+1)) by omega)
    rw [Nat.mul_add,Nat.mul_add (2^(a.k+1)) _ (4*(a.scale*(a.k+1)))] at g
    exact g
  have y := Nat.mul_le_mul_left a.period d
  rw [Nat.mul_add,←Nat.mul_assoc _ _ 5,←half] at y
  have z : Parity.weight a.x≤a.half := by
    have c := Nat.le_mul_of_pos_left (2^a.index) a.ref.positive
    refine Nat.le_trans ?_ c
    have r := Nat.lt_two_pow_self (n:=a.k+1)
    have := h.2
    have := Parity.bound a.x
    unfold index
    omega
  have := a.halfPos
  rw [ticks,time];omega

theorem arrives (h : a.active)
    (y : Row) (g : ∀j>a.point,y j=run a.seed a.date j) :
    run y (a.ticks-a.date) a.site=y a.point := by
  have d := a.beforeCapture h
  have r : a.point+↑(a.ticks-a.date:Nat)=a.site := by have := a.east;unfold point;omega
  have z : run (run a.seed a.date) (a.ticks-a.date) (a.point+↑(a.ticks-a.date:Nat))=
      run a.seed a.date a.point := by
    rw [←run_add,Nat.add_sub_of_le (by omega),r,a.liveBit h,a.late h]
  rw [←r]
  exact TrackReturn.transfer _ _ _ _ g z

end Device
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Spark
