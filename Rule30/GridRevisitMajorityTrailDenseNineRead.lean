import Rule30.GridRevisitMajorityTrailDenseNineLane

/-!
All 512 possible nine-bit payloads. The same physical continuation classifies each by five zeros at a prescribed start and no different payload can match at that start.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Dense
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y z : Row} {j i : Int} {n d k p t : Nat}

namespace Nine

variable {w : Nat} {a b : Word}

def row (a : Word) : Row := fun i=>
  if 0≤i ∧ i<30 then (guard+a.val).testBit i.toNat else false

theorem pin (a : Word) (l : n<9) : row a n=a.val.testBit n := by
  have c : ∀a : Word,(guard+a.val)%512=a.val := by decide +kernel
  have r := congrArg (fun k=>Nat.testBit k n) (c a)
  change ((guard+a.val)%2^9).testBit n=_ at r
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] at r
  rw [row,if_pos (by omega),Int.toNat_ofNat,r]

theorem fixed (a b : Word) (l : j<0 ∨ 9≤j) : row a j=row b j := by
  unfold row
  split
  · have c : ∀a : Word,(guard+a.val)>>>9=guard>>>9 := by decide +kernel
    have r := congrArg (fun k=>Nat.testBit k (j.toNat-9)) ((c a).trans (c b).symm)
    dsimp only at r
    rwa [Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.add_sub_cancel' (by omega)] at r
  rfl

theorem narrow (a : Word) (l : j<0 ∨ 30≤j) : row a j=false :=
  if_neg (by omega)

theorem ready (a : Word) : Lane seed a (row a) := by
  refine ⟨?_,fun _ i=>narrow _ (.inr i)⟩
  intro j l
  rw [read (layout a).1 l,row]
  split
  · rw [Int.toNat_ofNat]
  rename_i u
  have m : 30≤j := by omega
  have c : ∀a : Word,(guard+a.val)>>>30=0 := by decide +kernel
  have r:=congrArg (fun k=>Nat.testBit k (j-30)) (c a)
  dsimp only at r
  rwa [Nat.testBit_shiftRight,Nat.add_sub_cancel' m,Nat.zero_testBit] at r

theorem Lane.read (h : Lane w a x) (c : (scan k w).testBit (32*a.val)=true) :
    ∃t≤k,Window x t 4 := by
  induction k generalizing x w with
  | zero =>
    exact ⟨0,by decide,window.mpr (by rw [Ruler.origin];exact (clear_at h).mp c)⟩
  | succ k ih =>
    rw [scan,Nat.testBit_or,Bool.or_eq_true] at c
    rcases c with m|m
    · exact ⟨0,by omega,window.mpr (by rw [Ruler.origin];exact (clear_at h).mp m)⟩
    obtain ⟨u,l,b⟩:=ih h.tick m
    exact ⟨1+u,by omega,window.mpr (by rw [Ruler.add];exact window.mp b)⟩

theorem visits (a : Word) : ∃t≤1924, Window (row a) t 4 :=
  (ready a).read (by rw [checked];exact (layout a).2.2)

end Nine

end Rule30.Grid.Revisit.Majority.Trail.Dense
