import Rule30.CopperTwiceLive

/-! The two writes give an elapsed time equal to eleven plus
16 M (M+1) strobes, where M is two to the block length. Unit
stride suffices for every even block length from 108 onward.
For a two-cell block a family of odd strides works instead. -/
namespace Rule30.Copper.Twice
open Rotor.Front.Pair.Compass
open Queue.Binary (body age elapsed)

def scale (m : Nat) := 2^length m
def epoch (m : Nat) := 11+16*scale m*(1+scale m)
def alt (m : Nat) := false::true::zeros m++block m

variable (m : Nat)

theorem zeroBody (k : Nat) : body (List.replicate k false)+1=2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,body,Nat.pow_succ,←ih]
    simp [Bool.toNat];omega

theorem value : body (block m)=scale m := by
  rw [block,body,body,scale,length,Nat.pow_add,show (2:Nat)^2=4 from rfl,←zeroBody]
  simp [zeros,Bool.toNat];omega

theorem positiveAge : age 0 (input true)+epoch m=age 3 (generated m) := by
  rw [show age 0 (input true)=29 from rfl,age,generated,Queue.Binary.appended,
    value,count,epoch,Nat.mul_add (16*scale m),Nat.mul_one,Nat.mul_assoc]
  change 29+(11+(16*scale m+16*(scale m*scale m)))=
    8*(2*(scale m+scale m*scale m)+5)
  omega

theorem negativeAge : age 0 (input false)+epoch m=age 3 (alt m) := by
  have e : body (alt m)=body (generated m)+1 := by
    rw [alt,generated,block]
    simp [body,Bool.toNat];omega
  have f := positiveAge m
  rw [show age 0 (input true)=29 from rfl,age] at f
  rw [show age 0 (input false)=45 from rfl,age,e]
  omega

theorem timer : elapsed (program m) (input true) 3=epoch m := by
  change age 3 (current m true 3).tape-age 0 (input true)=_
  rw [twoWrites,show (second m (tail true++generated m)).tape=generated m from rfl,
    ←positiveAge]
  omega

structure Setup where
  m : Nat
  stride : Nat
  wait : Nat
  odd : stride%2=1
  phase : stride%13=1
  atLaunch : stride * epoch m=date wait

def short (k : Nat) : Setup where
  m := 0
  stride := 2556931685622890946980274627380289+period*(13*k)
  wait := 163+331*(13*k)
  odd := by unfold period;omega
  phase := by unfold period;omega
  atLaunch := by
    rw [show epoch 0=331 from rfl,date,span]
    unfold period
    omega

def unit (k : Nat) : Setup where
  m := 53+k
  stride := 1
  wait := 2^(2*k)*(1+scale (53+k))
  odd := rfl
  phase := rfl
  atLaunch := by
    rw [Nat.one_mul,epoch,date,span,Nat.add_comm 11,←Nat.mul_assoc period]
    have a : 16*scale (53+k)=period*2^(2*k) := by
      rw [scale,show length (53+k)=108+2*k by unfold length;omega,
        Nat.pow_add,←Nat.mul_assoc,show 16*2^108=period by decide +kernel]
    rw [a]

end Rule30.Copper.Twice
