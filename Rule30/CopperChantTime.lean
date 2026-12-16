import Rule30.CopperChantAge

/-! The first alarm lands during the actual third high of the selected triple. It is already in transit before that third high. -/
namespace Rule30.Copper.Chant
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
set_option Elab.async false
set_option maxRecDepth 4096

variable (P : Word) (n : Nat)

theorem estimated (j : Nat) :
    (rig P n).time seedTape (K n+j)=
      (rig P n).period*(lengthAt n*(2^j*(2*body (current P n true (K n+j)).tape+5))-517) := by
  rw [Socket.time,Socket.strobe,Queue.Binary.elapsed,input,age,Nat.pow_add,Nat.mul_assoc]
  rfl

theorem third :
    (rig P n).time seedTape (K n+10)=(rig P n).period*(lengthAt n*529408-517) := by
  rw [estimated,last]
  rfl

theorem later :
    (rig P n).period*(lengthAt n*1000000-517)≤(rig P n).time seedTape (K n+11) := by
  rw [estimated]
  apply Nat.mul_le_mul_left
  apply Nat.sub_le_sub_right
  apply Nat.mul_le_mul_left
  let v := (current P n true (K n+11)).tape
  have h : 4096≤body v+1 := Nat.le_trans
    (Nat.pow_le_pow_right (show 0<(2:Nat) by decide) (afterLast P n))
    (Queue.Binary.bounds v).1
  unfold v at h
  rw [show (2:Nat)^11=2048 by decide]
  omega

theorem window :
    (rig P n).time seedTape (K n+10) < due (rig P n) ∧
    due (rig P n)<(rig P n).time seedTape (K n+11) := by
  have l := abundant n
  let p := (rig P n).period
  have e : 0<p := Nat.two_pow_pos _
  have a : lengthAt n*529408-517<259*delta n := by unfold delta;omega
  have b : 259*delta n+332≤lengthAt n*1000000-517 := by unfold delta;omega
  have f := Nat.mul_lt_mul_of_pos_left a e
  have g := Nat.mul_le_mul_left p b
  rw [Nat.mul_add p, Nat.mul_left_comm p 259] at g
  rw [Nat.mul_left_comm p 259] at f
  have z := later P n
  rw [third,due,links,Socket.tick]
  rw [show (rig P n).elapsed=delta n from rfl]
  unfold p at *
  omega

end Rule30.Copper.Chant
