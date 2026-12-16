import Rule30.PentaVeilMask
import Rule30.CompassQueueFast
import Rule30.CompassChimeLatch
import Rule30.WatchHeadSplitHeader

/-! A small panel for distinguishing two genuinely generated
singletons at one common contact. The head contains just 11. -/
namespace Rule30.Penta.Bridge
open Rotor.Front.Pair.Compass
open Queue (Panel)
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def q : Panel := ⟨HeadSplit.bare 0 0,2,by decide +kernel⟩

theorem stepSize : q.P=8 := rfl

theorem blank : Top q.e.seed (-27) 0x18000000 := by
  change Top (HeadSplit.header 0 0) _ _
  intro i
  by_cases l : i<29
  · exact (show ∀j : Fin 29,HeadSplit.header 0 0 (-27+↑j.val)=(0x18000000:Nat).testBit j.val
      by decide +kernel) ⟨i,l⟩
  rw [HeadSplit.above _ _ _ (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by decide : 0x18000000<2^29)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

def seed := Ray.walk 0x18000000 1

theorem start : Top (q.stream 0) (-27) seed := by
  rw [q.fromSeed,Nat.mul_zero,Nat.zero_add]
  exact blank.run 1

theorem reference (i : Nat) :
    Top (q.stream 0) (-27+↑i) (seed >>> i) := start.higher i

private theorem whereAt (j i : Nat)
    (h : Ray.walk (seed >>> i) (8*2^j)=(seed >>> i) ^^^ 1) :
    q.tap j= -27+↑i := by
  have f : Rightmost (q.stream (0+2^j*1)) (q.stream 0) (q.tap j) := by
    refine ⟨?_,fun k l => q.periodic _ _ _ _ l⟩
    rw [q.stride,decide_eq_true (by decide : 1%2=1),Bool.xor_true]
    simp
  apply f.unique
  rw [←q.offset,stepSize,Nat.mul_one]
  exact (reference i).changed h

def dist : Nat → Nat
  | 0 => 7
  | 1 => 16
  | _ => 27

theorem taps (i : Fin 3) : q.tap (Veil.rank i.val)= -↑(dist i.val) := by
  rcases i with ⟨_|_|_|i,h⟩
  · exact whereAt 1 20 (by decide +kernel)
  · exact whereAt 4 11 (by decide +kernel)
  · exact whereAt 7 0 (by decide +kernel)
  omega

end Rule30.Penta.Bridge
