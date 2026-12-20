import Rule30.BobbinRelayRailTwentyThreeParallelFieldWake
import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPower

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
There are two literal programs with the same receiver suffix.
Their 34-bit difference concentrates into a single generated
pin at tick nine for every input count. Both executions are
untouched ordinary Rule 30 runs.
-/

namespace Field.Wake
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat}

def mask : Nat := 0x1afa51343
def sample : Nat := 0x3e28f8a3e28f8ba8
def flip (s : Tape) : Tape := fun j => s j ^^ mask.testBit j

theorem short (l : 34≤j) (s : Tape) : flip s j=s j := by
  have h := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : mask<2^34)
    (Nat.pow_le_pow_right (by decide) l))
  rw [flip,h,Bool.xor_false]

private theorem far (g : ∀j,k≤j → x j=y j) (r : Nat) :
    ∀j,k+2*r≤j → steps x r j=steps y r j := by
  induction r with
  | zero => exact g
  | succ r ih =>
    intro j l
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤j)
    rw [Nat.add_comm 2 t,steps,steps,push,push,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private theorem values (s : Tape) :
    ∀j<62,prefixTape plate s j=sample.testBit j := by
  have e (r : Fin 62) : prefixTape plate empty r.val=sample.testBit r.val := by
    decide +revert +kernel
  intro j l
  rw [early _ _ empty j (by rw [show width plate=90 by rfl];omega)]
  exact e ⟨j,l⟩

private theorem crunch (z : Bool) :
    (Repeat.manyBits (input z) sample ^^^
      Repeat.manyBits (input z) (sample ^^^ mask))=1 := by cases z <;> decide +kernel

private theorem nine (h : Running x n i true) :
    trace (steps x 9) n 9=input (i==0) := by
  have a : Future x n (incoming (i==0)) := headTrace h
  have q : ∀z,Future x n (incoming z) → trace (steps x 9) n 9=input z := by
    intro z f
    cases z
    · exact (Live.split (x:=x) (n:=n) (u:=input false) (a:=following false) f).1
    · exact (Live.split (x:=x) (n:=n) (u:=input true) (a:=following true) f).1
  exact q _ a

theorem concentrate (hn : 2≤n) (h : Running x n i true)
    (a : ∀j<n,x j=y j) (d : drop x n=prefixTape plate s)
    (f : drop y n=flip (prefixTape plate s)) :
    steps y 9=set x n (!(i==0)) := by
  have u := Machine.Fixed.localState hn h a
  have w : ∀j<62,drop x n j=sample.testBit j := by rw [d];exact values s
  have v : ∀j<62,drop y n j=(sample ^^^ mask).testBit j := by
    intro j hj
    rw [f,flip,Nat.testBit_xor,values s _ hj]
  have g : ∀j,n+34≤j → x j=y j := by
    intro j hj
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤j)
    change drop x n r=drop y n r
    rw [d,f,short (by omega)]
  funext j
  by_cases l : j<n
  · rw [set,RingScan.replace,if_neg (by omega),Machine.Fixed.tickSame a 9 j l]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤j)
  by_cases b : r<62
  · have e : (steps x 9 (n+r) ^^ steps y 9 (n+r))=(1:Nat).testBit r := by
      change (drop (steps x 9) n r ^^ drop (steps y 9) n r)=_
      rw [Repeat.before,Repeat.before,nine h,nine u,fillLocalMany w _ _ b,
        fillLocalMany v _ _ b,Repeat.many_ok,Repeat.many_ok,←Nat.testBit_xor,crunch]
    by_cases q : r=0
    · subst r
      rw [Nat.add_zero,pin h d] at e
      rw [Nat.add_zero,set,RingScan.replace,if_pos rfl]
      exact (by decide : ∀p t : Bool,(p ^^ t)=(1:Nat).testBit 0 → t=(!p)) _ _ e
    have z : (1:Nat).testBit r=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1<2^1)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [set,RingScan.replace,if_neg (by omega)]
    rw [z] at e
    exact (by decide : ∀p t : Bool,(p ^^ t)=false → t=p) _ _ e
  rw [set,RingScan.replace,if_neg (by omega),far g 9 _ (by omega)]

end Field.Wake

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
