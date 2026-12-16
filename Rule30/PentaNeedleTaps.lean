import Rule30.PentaNeedleTrain
import Rule30.CompassQueueFast
import Rule30.WatchHeadSplitHeader

/-! A period-eight sender. The two phases at the five contact ranks
can be selected by a single initial cell left of its returning header. -/
namespace Rule30.Penta.Needle.One
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HeadContact (Train)
set_option Elab.async false

theorem blank : Top (HeadSplit.header 4 15) (-8) 0x3f00 := by
  intro i
  by_cases l : i<14
  · exact (show ∀j : Fin 14,HeadSplit.header 4 15 (-8+↑j.val)=(0x3f00:Nat).testBit j.val
      by decide +kernel) ⟨i,l⟩
  rw [HeadSplit.above _ _ _ (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by decide : 0x3f00<2^14)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

def train : Train where
  seed := HeadSplit.header 4 15
  site := 0
  period := 8
  active := by decide
  start := (HeadSplit.bare 4 15).start
  ready := blank.returns (k:=8) (P:=8) (by decide +kernel)

def dist : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 7
  | _ => 8

private theorem locate (j i : Nat)
    (g : Ray.walk (0x3f00 >>> i) (8*2^j)=(0x3f00 >>> i) ^^^ 1) :
    train.ray j= -8+↑i := by
  have a : Rightmost (train.phase (2^j)) train.seed (train.ray j) := by
    have h := train.armed j 1
    have v := train.value j 1
    rw [Nat.mul_one] at h v
    have lo := (train.bounds j).1
    exact ⟨by rw [v,train.start.2 _ (by unfold Train.ray;omega)];decide,h⟩
  exact a.unique ((blank.higher i).changed g)

theorem taps (i : Fin 5) : train.ray i.val= -↑(dist i.val) := by
  rcases i with ⟨_|_|_|_|_|i,h⟩
  · exact locate 0 7 (by decide +kernel)
  · exact locate 1 6 (by decide +kernel)
  · exact locate 2 4 (by decide +kernel)
  · exact locate 3 1 (by decide +kernel)
  · exact locate 4 0 (by decide +kernel)
  omega

def phase (b : Bool) : Nat := if b then 30 else 29
def data (b : Bool) : Nat := if b then 15261 else 15133
def bit (b : Bool) : Key
  | 0 => !b
  | 1 => b
  | 2 => true
  | 3 => b
  | _ => !b

theorem later (b : Bool) :
    Top (train.phase (phase b)) (-8) (Ray.walk (data b) 162) := by
  have h := blank.run (8*phase b)
  rw [show Ray.walk 0x3f00 (8*phase b)=Ray.walk (data b) 162 by
    cases b <;> decide +kernel] at h
  exact h

theorem bits (b : Bool) (i : Fin 5) : table train (phase b) 0 i.val=bit b i.val := by
  have f : dist i.val≤8 := (show ∀j : Fin 5, dist j.val≤8 by decide) i
  have g := later b (8-dist i.val)
  rw [show (-8:Int)+↑(8-dist i.val:Nat)= -↑(dist i.val) by omega] at g
  rw [table,Nat.add_zero,taps i,g]
  exact (show ∀c : Bool,∀j : Fin 5,
    (Ray.walk (data c) 162).testBit (8-dist j.val)=bit c j.val by decide +kernel) b i

end Rule30.Penta.Needle.One
