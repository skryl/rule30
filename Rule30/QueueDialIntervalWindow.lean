import Rule30.QueueDialIntervalEarly

/-! The first authentic sample and the later common capture are both strictly inside the same generated command. -/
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

namespace Device
variable (a : Device)

theorem reducedDuration : a.duration=2^a.k*(4*(a.scale*(a.k+1)))+1 := by
  rw [duration,Nat.pow_add,show 2^2=4 from rfl,Nat.mul_assoc]

theorem bounds (h : a.active) :
    a.pre+a.launch<a.early ∧ a.early<a.duration ∧ a.duration<a.pre+a.next := by
  have z := Nat.two_pow_pos a.k
  have t : 16≤a.U := by
    have p := Nat.two_pow_pos a.cap
    rw [Portal.Test.U,Nat.pow_add,show 2^4=16 from rfl];omega
  refine ⟨by rw [early];omega,?_,?_⟩
  · have b := a.small h.2
    have l := Parity.bound a.u
    have v : a.x.length≤a.U := Nat.le_add_left _ _
    rw [h.1,List.length_cons] at v
    rw [a.reduced h,a.reducedDuration]
    apply Nat.lt_succ_of_le
    apply Nat.mul_le_mul_left
    rw [Nat.mul_succ]
    unfold scale
    omega
  have w : a.epoch+a.next=Portal.stamp a.scale (a.k+1)
      (atRank a.P a.W (a.k+1)).tape := Portal.reaches _ (c:=a.runner) rfl (a.moving h.2)
  rw [Portal.stamp,age,Portal.dwell,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc,
      Nat.mul_left_comm (2^a.k) 2,Nat.mul_left_comm (2^a.k) 2] at w
  have l := Nat.le_mul_of_pos_right (2^a.k)
    (show 0<2*Binary.body (atRank a.P a.W (a.k+1)).tape+5 by omega)
  rw [pre,a.reducedDuration]
  omega

theorem timing (h : a.active) :
    a.period*(a.pre+a.launch)<a.date ∧ a.date<a.ticks ∧
    a.ticks<a.period*(a.pre+a.next) := by
  have l := a.ref.positive
  obtain ⟨c,d,f⟩ := a.bounds h
  exact ⟨Nat.mul_lt_mul_of_pos_left c l,Nat.mul_lt_mul_of_pos_left d l,
    Nat.mul_lt_mul_of_pos_left f l⟩

theorem arrives (h : a.active)
    (y : Row) (g : ∀j>a.point,y j=run a.seed a.date j) :
    run y (a.ticks-a.date) a.site=y a.point := by
  have d := (a.timing h).2.1
  have r : a.point+↑(a.ticks-a.date:Nat)=a.site := by have := a.east;unfold point;omega
  have z : run (run a.seed a.date) (a.ticks-a.date) (a.point+↑(a.ticks-a.date:Nat))=
      run a.seed a.date a.point := by
    rw [←run_add,Nat.add_sub_of_le (by omega),r,a.liveBit h,a.late h]
  rw [←r]
  exact TrackReturn.transfer _ _ _ _ g z

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Interval
