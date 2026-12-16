import Rule30.QueueDialFactorContact

/-! The two products stay within a factor of two. Even the shortest contact delay lies after launch, and the longest remains inside that command. -/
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

theorem floorPos : 0<a.floor :=
  Nat.pow_pos (by unfold low;omega)

theorem quotaBound : 16≤a.U := by
  have z := Nat.two_pow_pos a.cap
  rw [Portal.Test.U,Nat.pow_add,show 2^4=16 from rfl];omega

theorem bounded : a.floor*a.size≤a.duration ∧ a.duration≤2*(a.floor*a.size) := by
  have l := lower a.k a.x.length (Portal.mirror a.x)
  have u := upper a.k a.x.length (Portal.mirror a.x)
  rw [show (Portal.mirror a.x).length=a.x.length from List.length_map _] at l u
  unfold duration other floor
  rw [←Nat.mul_assoc 2]
  exact ⟨Nat.mul_le_mul_right _ l,Nat.mul_le_mul_right _ (Nat.le_trans u (tight ..))⟩

theorem total : a.floor*a.size+a.floor=2^a.k*(4*(a.scale*(a.k+1))) := by
  have d : a.size+1=2*half a.k*a.quota := full _ a.positiveQuota
  rw [show a.floor*a.size+a.floor=a.floor*(a.size+1) by rw [Nat.mul_add,Nat.mul_one],
    d,half,Nat.pow_succ,quota,scale,show 4=2*2 from rfl]
  ac_rfl

def launch := Portal.timing a.scale (program a.P) (input a.W) a.k
def next := Portal.timing a.scale (program a.P) (input a.W) (a.k+1)

theorem initial : a.pre+1=a.epoch := by
  apply Nat.sub_add_cancel
  rw [Portal.Test.epoch,age,Nat.pow_zero,Nat.one_mul];omega

theorem starts (h : a.Valid) :
    a.epoch+a.launch=Portal.stamp a.scale a.k a.tape :=
  Portal.reaches _ (c:=a.runner) rfl (a.current h)

theorem span (h : a.Valid) :
    a.pre+a.launch<a.duration ∧ a.duration<a.pre+a.next := by
  obtain ⟨x,y⟩ := a.bounded
  have l := a.starts h
  have r : a.epoch+a.next=Portal.stamp a.scale (a.k+1)
      (atRank a.P a.W (a.k+1)).tape :=
    Portal.reaches _ (c:=a.runner) rfl (a.moving h)
  have f := a.total
  have d := a.floorPos
  have b := a.small h
  have p := a.initial
  have u : a.U≤a.scale := Nat.le_mul_of_pos_left _ d
  have k := Nat.two_pow_pos a.k
  have g := a.quotaBound
  constructor
  · have c : a.floor≤2^a.k*a.scale := Nat.le_trans
      (Nat.le_mul_of_pos_right _ a.positiveU) (Nat.le_mul_of_pos_left _ k)
    have z : 2^a.k*(2*Binary.body a.tape+5)<2^a.k*(3*a.scale) :=
      Nat.mul_lt_mul_of_pos_left (by omega) k
    rw [Portal.stamp,age,Portal.dwell,Nat.mul_left_comm (2^a.k) 4] at l
    rw [Nat.mul_succ,Nat.mul_add 4,Nat.mul_add,Nat.mul_left_comm (2^a.k) 4,Nat.mul_left_comm (2^a.k) 4] at f
    rw [Nat.mul_left_comm _ 3] at z
    omega
  rw [Portal.stamp,Portal.dwell,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm _ 2] at r
  omega

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
