import Rule30.CopperGuardCompactBatch

/-!
The shorter Batch patch uses fewer than nine contact times in
cells. The earlier placement used more than forty. The phase and
finite program do not distinguish the inputs.
-/
namespace Rule30.Copper.GuardCompact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Watched.Control (Pair push)

open Rotor.Front.Pair.Compass
open Queue.Binary (age body)
open GuardFork (Socket)
open GuardBatch (T socket volume)

variable (s n : Nat)

theorem units : 32768*2^GuardBatch.rank s n≤(socket s n).elapsed := by
  have e := GuardBatch.originLt s n s (Nat.le_refl _)
  have a := (Queue.Binary.bounds (Siren.render (Siren.train (volume s n)))).1
  have f : 32768≤2^(Siren.render (Siren.train (volume s n))).length := by
    change 2^15≤_
    apply Nat.pow_le_pow_right (by decide : 0<2)
    rw [Siren.lengthTrain]
    unfold volume;omega
  have g : 32769≤2*body (Siren.render (Siren.train (volume s n)))+5 := by omega
  have v := Nat.mul_le_mul_left (2^GuardBatch.rank s n) g
  have l : 32768*2^GuardBatch.rank s n≤GuardBatch.target s n := by
    unfold GuardBatch.target GuardBatch.loadAge age;omega
  exact Nat.le_trans l (Nat.le_mul_of_pos_left _
    (show 0<GuardBatch.mult s n by have := GuardBatch.odd s n;omega))

theorem rayBound : -(↑(T s n):Int)+8192≤8*(socket s n).ray := by
  let k := GuardBatch.rank s n+1
  let H := (socket s n).period*2^k
  have h : (GuardBatch.clock s n).distance k≤(GuardBatch.clock s n).B k :=
    (Odometer.first_spec ..).1
  have g : (GuardBatch.clock s n).B k≤((0:Int)-Copper.bottom (-1) H).toNat :=
    (Odometer.first_spec ..).1
  have l : 16384*H≤T s n := by
    unfold H k
    rw [Nat.pow_succ,Nat.mul_left_comm,T,Socket.tick]
    exact Nat.mul_le_mul_left _ (by have := units s n;omega)
  have a : 16≤H := by
    unfold H
    rw [GuardBatch.fixedPeriod]
    have := Nat.two_pow_pos k;omega
  change -(↑(T s n):Int)+8192≤8*(0-↑((GuardBatch.clock s n).distance k))
  unfold Copper.bottom at g;omega

theorem size : patchSize (rig s n)<9*T s n ∧ 40*T s n<(socket s n).cells := by
  have a := slow s n
  have g := rayBound s n
  have u := (distance (T s n)).1
  have v : (socket s n).width=40 := by
    change (Queue.Fast.raw GuardBatch.program).length=40
    decide
  have e : (socket s n).ray+↑(T s n)=(socket s n).port+31 := (socket s n).position
  have w : (socket s n).ray≤0 := (socket s n).east
  have m := (geometry (rig s n) []).2.1
  change (↑(socket s n).width-((socket s n).port-41*↑(links (T s n)))-
    floor (rig s n)-1).toNat<9*T s n ∧ _
  rw [Socket.cells,Socket.station,GuardBatch.links]
  have z : (socket s n).floor+1= -327 := (GuardBatch.geometry s n []).1
  change _ ∧ 40*T s n<(↑(socket s n).width-((socket s n).port-41*↑(T s n+1:Nat))-
    (socket s n).floor-1).toNat
  omega

end Rule30.Copper.GuardCompact
