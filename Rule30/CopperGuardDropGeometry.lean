import Rule30.CopperGuardDropWall

/-!
All earlier real heads lie well east of the detector, yet even
their latest possible direct westward arrivals precede the end
of the protected interval by more than 79 contact times.
-/
namespace Rule30.Copper.GuardDrop
open Rotor.Front.Pair.Compass
open GuardRetry
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (Lower hit)
open Queue.Binary (age body)
open Ruler (frame)

variable (n : Nat)

def T (n : Nat) := (socket n).tick

theorem units : 4096*2^count n≤(socket n).elapsed := by
  have w := (Queue.Binary.bounds (Siren.flag++payload n)).1
  have r : 4096≤2^(Siren.flag++payload n).length := by
    change 2^12≤_
    apply Nat.pow_le_pow_right (by decide : 0<2)
    rw [List.length_append,show Siren.flag.length=4 from rfl,GuardRetry.payload,Siren.lengthTrain,skips]
    omega
  have b : 8195≤2*body (Siren.flag++payload n)+5 := by omega
  have e := Nat.mul_le_mul_left (2^count n) b
  have g := lateAge n
  rw [show age 0 (input false)=8227 from rfl,age] at g
  have z : 4≤2^count n := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤count n by unfold GuardRetry.count;omega)
  omega

theorem large : 8192≤T n := by
  have e : 1≤(socket n).elapsed := by have := units n;have := Nat.two_pow_pos (count n);omega
  rw [T,Socket.tick,fixedPeriod];omega

theorem reach : -(7*↑(T n):Int)+128≤8*(socket n).ray := by
  let k := count n+1
  let H := (socket n).period*2^k
  have h : (clock n).distance k≤(clock n).B k := (Odometer.first_spec ..).1
  have g : (clock n).B k≤((0:Int)-Copper.bottom (-1) H).toNat := (Odometer.first_spec ..).1
  have l : 2048*H≤T n := by
    unfold H k
    rw [Nat.pow_succ,Nat.mul_left_comm,T,Socket.tick]
    exact Nat.mul_le_mul_left _ (by have := units n;omega)
  have a : 16≤H := by
    unfold H
    rw [fixedPeriod]
    have := Nat.two_pow_pos k;omega
  change -(7*↑(T n):Int)+128≤8*(0-↑((clock n).distance k))
  unfold Copper.bottom at g;omega

theorem size : (socket n).origin=top (T n)+31 := by
  rw [Socket.origin,links,top,T];omega

theorem lowSide : Lower (run (initialRow n false) (T n)) (top (T n)) 4 := by
  have p : Coupler.Panel _ _ := GuardRetry.fit n (input false)
  intro i
  have e := (socket n).place
  rw [GuardRetry.installed,startRow,Copper.translate,
    show (socket n).station+(top (T n)-↑i)=(socket n).port-↑i by rw [size] at e;omega]
  exact p.1 i

def emitter (n i s : Nat) := (clock n).tap (i+1)-(socket n).station+↑s

theorem window (i s : Nat) (l : i≤count n) (e : s≤T n) :
    top (T n)-↑(T n)≤emitter n i s ∧
    s+(emitter n i s).toNat≤44*T n ∧ 42≤(emitter n i s).toNat := by
  have r : (socket n).ray≤(clock n).tap (i+1) := by
    rcases Nat.eq_or_lt_of_le l with rfl|d
    · exact Int.le_refl _
    exact Int.le_of_lt ((clock n).decreasing (Nat.succ_lt_succ d))
  have u : (clock n).tap (i+1)≤0 := by
    change (0:Int)-↑((clock n).distance (i+1))≤0
    omega
  have p := (socket n).place
  have h : (socket n).ray+↑(T n)=(socket n).port+31 := (socket n).position
  have z := reach n
  have a := large n
  rw [size] at p
  unfold top at p
  unfold emitter top
  omega

end Rule30.Copper.GuardDrop
