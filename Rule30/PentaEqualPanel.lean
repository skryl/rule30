import Rule30.PentaEqualSource
import Rule30.CompassQueueFastFilm

/-! Start with the canonical Veil input encoder. The two input bits
choose its phase. No additional mark is inserted in the source. -/
namespace Rule30.Penta.Equal
open Rotor.Front.Pair.Compass
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
open Bridge (q stepSize)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable {x y : Bool}

def phase (x y : Bool) : Nat := (if x then 0 else 2)+(if x=y then 0 else 16)
def raw (x y : Bool) := q.stream (phase x y)
def bits (x y : Bool) : Nat :=
  match x,y with
  | false,false => 189622504940
  | false,true => 189623989463
  | true,false => 188979801488
  | true,true => 188978561024

def dist : Nat → Nat
  | 0 => 7
  | 1 => 16
  | 2 => 27
  | _ => 36

theorem blank : Top q.e.seed (-36) 0x3000000000 := by
  change Top (HeadSplit.header 0 0) _ _
  intro i
  by_cases l : i<38
  · exact (show ∀j : Fin 38,HeadSplit.header 0 0 (-36+↑j.val)=(0x3000000000:Nat).testBit j.val
      by decide +kernel) ⟨i,l⟩
  rw [HeadSplit.above _ _ _ (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by decide : 0x3000000000<2^38)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem cropped (x y : Bool) : Top (raw x y) (-36) (bits x y) := by
  have h := blank.run (8*phase x y+1)
  rw [show Ray.walk 0x3000000000 (8*phase x y+1)=bits x y by cases x <;> cases y <;> decide +kernel] at h
  rw [raw,q.fromSeed,stepSize]
  exact h

theorem independent (x y b c : Bool) (i : Nat) (l : 38≤i) :
    raw x y (-36+↑i)=raw b c (-36+↑i) := by
  have h (a d : Bool) : bits a d<2^i :=
    Nat.lt_of_lt_of_le (show bits a d<2^38 by cases a <;> cases d <;> decide)
      (Nat.pow_le_pow_right (by decide) l)
  rw [cropped x y,cropped b c,Nat.testBit_lt_two_pow (h x y),Nat.testBit_lt_two_pow (h b c)]

set_option maxRecDepth 40000 in
theorem far : q.tap 10= -36 := by
  have f : Rightmost (q.stream (0+2^10*1)) (q.stream 0) (q.tap 10) := by
    refine ⟨?_,fun k l => q.periodic _ _ _ _ l⟩
    rw [q.stride,decide_eq_true (by decide : 1%2=1),Bool.xor_true]
    simp
  apply f.unique
  rw [←q.offset,stepSize,Nat.mul_one]
  have h : Top (q.stream 0) (-36) 188978561024 := cropped true true
  have z : Queue.Fast.Film.Checks 188978561024 38 14 (8*2^10) (188978561024 ^^^ 1) := by
    decide +kernel
  exact h.changed (Queue.Fast.Film.verify z)

theorem taps (i : Fin 4) : q.tap (Veil.rank i.val)= -↑(dist i.val) := by
  rcases i with ⟨_|_|_|_|i,h⟩
  · exact Bridge.taps 0
  · exact Bridge.taps 1
  · exact Bridge.taps 2
  · exact far
  omega

end Rule30.Penta.Equal
