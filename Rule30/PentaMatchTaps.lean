import Rule30.PentaVeilMask
import Rule30.CompassQueueFastFilm
import Rule30.PentaObserver

namespace Rule30.Penta.Match
open Rotor.Front.Pair.Compass
open Queue (Panel)
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def q : Panel := Chime.device [false]

theorem stepSize : q.P=32 := rfl

theorem blank : Top q.e.seed (-39) 0x28000000000 := by
  change Top (HeadSplit.header 1 0) _ _
  intro i
  by_cases l : i<42
  · exact (show ∀j : Fin 42,HeadSplit.header 1 0 (-39+↑j.val)=(0x28000000000:Nat).testBit j.val
      by decide +kernel) ⟨i,l⟩
  rw [HeadSplit.above _ _ _ (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by decide : 0x28000000000<2^42)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem start : Top (q.stream 0) (-39) 0x36000000000 := by
  rw [q.fromSeed,Nat.mul_zero,Nat.zero_add]
  exact blank.run 1


theorem reference (i : Nat) :
    Top (q.stream 0) (-39+↑i) (0x36000000000 >>> i) := start.higher i

theorem whereAt (j i : Nat)
    (h : Ray.walk (0x36000000000 >>> i) (32*2^j)=(0x36000000000 >>> i) ^^^ 1) :
    q.tap j= -39+↑i := by
  have f : Rightmost (q.stream (0+2^j*1)) (q.stream 0) (q.tap j) := by
    refine ⟨?_,fun k l => q.periodic _ _ _ _ l⟩
    rw [q.stride,decide_eq_true (by decide : 1%2=1),Bool.xor_true]
    simp
  apply f.unique
  rw [←q.offset,stepSize,Nat.mul_one]
  exact (reference i).changed h

def dist : Nat → Nat
  | 0 => 15
  | 1 => 25
  | 2 => 34
  | _ => 39

theorem taps (i : Fin 4) : q.tap (Veil.rank i.val)= -↑(dist i.val) := by
  have a (j k : Nat) (g : Queue.Fast.Film.Checks (0x36000000000 >>> k) 42 16
      (32*2^j) ((0x36000000000 >>> k) ^^^ 1)) := whereAt j k (Queue.Fast.Film.verify g)
  rcases i with ⟨_|_|_|_|i,h⟩
  · exact a 1 24 (by decide +kernel)
  · exact a 4 14 (by decide +kernel)
  · exact a 7 5 (by decide +kernel)
  · exact a 10 0 (by decide +kernel)
  omega

end Rule30.Penta.Match
