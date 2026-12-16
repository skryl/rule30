import Rule30.CopperGuardDropLate

/-!
All earlier loss sites are strictly between the fixed detector
and the later selected incoming bit. The leading-zero pop ends
before one eighth of the prepared time.
-/
namespace Rule30.Copper.GuardDrop
open Rotor.Front.Pair.Compass
open GuardRetry
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (Lower hit)
open Queue.Binary (age body)
open Ruler (frame)

open Pulse (Word)

theorem younger {i j : Nat} {u v : Word} (a : i+3≤j) (b : u.length<v.length) :
    8*age i u≤age j v := by
  have c := (Queue.Binary.bounds u).2
  have d := (Queue.Binary.bounds v).1
  have e := Nat.pow_le_pow_right (by decide : 0<2) b
  rw [age,age,←Nat.mul_assoc,show 8*2^i=2^(i+3) by rw [Nat.pow_add,Nat.mul_comm]]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) a) (by omega)

theorem early {n j : Nat} (h : j<skips n) :
    8*tick n false (GuardRetry.slot j+1)≤T n := by
  have a := GuardRetry.absolute false (GuardRetry.slot j+1)
  rw [GuardRetry.nextHead] at a
  have b := GuardRetry.lateAge n
  have c : 8*age (GuardRetry.slot j+1) (true::true::false::Siren.render (Siren.train j))≤
      age (count n) (Siren.flag++GuardRetry.payload n) := by
    apply younger (by unfold GuardRetry.count GuardRetry.slot;omega)
    simp only [GuardRetry.payload,List.length_cons,List.length_append,Siren.lengthTrain,
      show Siren.flag.length=4 from rfl]
    omega
  rw [tick,T,Socket.tick,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem behind {n j s : Nat} (h : j<skips n) (g : Window n (GuardRetry.slot j) s) :
    emitter n (GuardRetry.slot j) s+16<(socket n).origin := by
  have a := early h
  have b := g.2.1
  have p := (socket n).place
  have e : (socket n).ray+↑(T n)=(socket n).port+31 := (socket n).position
  have r := reach n
  have u : (clock n).tap (GuardRetry.slot j+1)≤0 := by
    change (0:Int)-↑((clock n).distance (GuardRetry.slot j+1))≤0
    omega
  unfold emitter;omega

end Rule30.Copper.GuardDrop
