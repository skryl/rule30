import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteTallySigned
import Rule30.BobbinRelayRailTwentyThreeParallelFieldWritePin

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Positive, zero and even the underflow case have an identical
single-site operand interface. The leading word sends at least
one full pulse in all cases, so the pin cannot know the carry yet.
-/

namespace Field.Write.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d sub : Bool}


theorem inlet (hn : 2≤n) (h : Running x n i c) (p : drop x n=block sub d s) :
    trace (steps x 8) (n+14) 8=eight := by
  have l := (leading hn h p).1
  rw [Nat.add_comm i] at l
  have t := l.split.1.future
  exact (Live.split (x:=x) (n:=n+14) (u:=eight) (a:=digits "1220") t).1

private theorem part (h : trace (steps x 8) n 8=eight) (p : drop x n=load d s) (l : j<34) :
    steps x 8 (n+j)=(Repeat.manyBits eight (code d)).testBit j := by
  have m : ∀j<34,drop x n j=(code d).testBit j := fun _ l => (congrFun p _).trans (if_pos l)
  change drop (steps x 8) n j=_
  rw [Repeat.before,h,fillLocalMany m _ _ l,Repeat.many_ok]

theorem pin (hn : 2≤n) (h : Running x n i c) (p : drop x n=block sub d s) :
    steps x 8 (n+31)=(!d) := by
  have z : drop x (n+14)=load d (prefixTape (finish sub) s) := Field.endStock p
  rw [show n+31=n+14+17 by rfl,part (inlet hn h p) z (by decide)]
  cases d <;> decide +kernel

private theorem bits (u v : Bool) :
    Repeat.manyBits eight (code u) ^^^ Repeat.manyBits eight (code v)=
      if u==v then 0 else 2^17 := by
  decide +revert +kernel

theorem pair (hn : 2≤n) (h : Running x n i c) (a : ∀j<n,x j=y j)
    (p : drop x n=block sub d s) (r : drop y n=block sub b s) :
    steps y 8=RingScan.replace (steps x 8) (n+31) (!b) := by
  have g := Machine.Fixed.localState hn h a
  have z : drop x (n+14)=load d (prefixTape (finish sub) s) := Field.endStock p
  have w : drop y (n+14)=load b (prefixTape (finish sub) s) := Field.endStock r
  have m : ∀k<n+14,x k=y k := by
    intro k l
    by_cases v : k<n
    · exact a k v
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤k)
    change drop x n j=drop y n j
    rw [p,r]
    exact Field.early [false] _ _ _ (by rw [show width [false]=14 by rfl];omega)
  funext k
  by_cases l : k<n+14
  · rw [RingScan.replace,if_neg (by omega),Machine.Fixed.tickSame m 8 k l]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n+14≤k)
  by_cases t : j=17
  · rw [t,RingScan.replace,if_pos rfl,pin hn g r]
  rw [RingScan.replace,if_neg (by omega)]
  by_cases e : j<34
  · have v : (steps x 8 (n+14+j) ^^ steps y 8 (n+14+j))=false := by
      rw [part (inlet hn h p) z e,part (inlet hn g r) w e,←Nat.testBit_xor,bits]
      split
      · simp
      rw [Nat.testBit_two_pow]
      simp [t,Ne.symm t]
    exact (by decide : ∀u v : Bool,(u ^^ v)=false → v=u) _ _ v
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 34≤j)
  rw [←Nat.add_assoc]
  exact congrFun ((out (by omega) w).trans (out (by omega) z).symm) k

end Field.Write.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
