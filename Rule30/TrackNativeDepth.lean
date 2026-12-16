import Rule30.TrackSeedResult

namespace Rule30.TrackNative
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackSeed

def bit (u : Word) (t : Nat) (i : Int) :=
  Ruler.frame (input u) t ((pad u:Int)-i)

theorem recBit (u : Word) (t : Nat) (i : Int) : bit u (t+1) i =
    (bit u t i ^^ (bit u t (i-1) || bit u t (i-2))) := by
  unfold bit Ruler.frame
  rw [run,step,localRule]
  congr 3 <;> omega

theorem past (u : Word) (t : Nat) {i : Int} (l : i<0) : bit u t i=false :=
  (right u t).2 _ (by omega)

theorem tipBit (u : Word) (t : Nat) : bit u t 0=true := by
  unfold bit Ruler.frame
  rw [Int.sub_zero];exact (right u t).1

theorem nextBit (u : Word) (t : Nat) : bit u (t+1) 1= !bit u t 1 := by
  rw [recBit,Int.sub_self,tipBit,Bool.true_or,Bool.xor_true]

theorem twiceBit (u : Word) (t : Nat) : bit u (t+1) 2= !bit u t 2 := by
  rw [recBit,Int.sub_self,tipBit,Bool.or_true,Bool.xor_true]

theorem period (u : Word) (i : Nat) (l : i<6) : bit u 8 i=bit u 0 i := by
  have z : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  have b3 (t : Nat) : bit u (t+1) 3=(bit u t 3 ^^ (bit u t 2 || bit u t 1)) := recBit ..
  have b4 (t : Nat) : bit u (t+1) 4=(bit u t 4 ^^ (bit u t 3 || bit u t 2)) := recBit ..
  have b5 (t : Nat) : bit u (t+1) 5=(bit u t 5 ^^ (bit u t 4 || bit u t 3)) := recBit ..
  rcases z with z|z|z|z|z|z <;> subst i <;>
    simp only [show (↑(2:Nat):Int)=2 by rfl,show (↑(3:Nat):Int)=3 by rfl,show (↑(4:Nat):Int)=4 by rfl,show (↑(5:Nat):Int)=5 by rfl,Int.natCast_zero,Int.natCast_one,tipBit,nextBit,twiceBit,b3,b4,b5] <;>
    generalize bit u 0 1=a <;> generalize bit u 0 2=b <;> generalize bit u 0 3=c <;>
    generalize bit u 0 4=d <;> generalize bit u 0 5=e <;>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

end Rule30.TrackNative
