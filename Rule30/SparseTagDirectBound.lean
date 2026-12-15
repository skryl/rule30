import Rule30.SparseTagDirect
import Rule30.HiddenTileDifferenceSplit

/-!
The original input and the installed finite patch each require n+1
distinct reader states when the two fields have the same length n.
Even a different reader per length has this lower bound.
-/
namespace Rule30.SparseTag

open Rotor.Front.Pair.Compass
open Ring.Peak.Color (Count regular)
open HiddenTile.Difference (patch partition eastHalf westHalf detector)

def pattern (n i : Nat) := List.replicate i true++List.replicate (n-i) false

theorem sizeCount {n i : Nat} (h : i≤n) :
    (pattern n i).length=n ∧ (pattern n i).count true=i := by
  have e (m : Nat) : (List.replicate m false).count true=0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ];simp [ih]
  simp [pattern,e]
  omega

variable {S : Type}

theorem boundaryBound (c : Count S) (init : S) (step : S → Bool → S) (flag : S → Bool)
    (n : Nat) (p q : Bits → Bits)
    (ok : ∀ u v : Bits, u.length=n → v.length=n →
      (flag ((p u++q v).foldl step init)=true ↔ u.count true≠v.count true)) :
    n+1≤c.size := by
  let phase (i : Nat) := (p (pattern n i)).foldl step init
  have test (i j : Nat) (hi : i≤n) (hj : j≤n) :
      flag ((q (pattern n j)).foldl step (phase i))=true ↔ i≠j := by
    have e := ok _ _ (sizeCount hi).1 (sizeCount hj).1
    rw [List.foldl_append,(sizeCount hi).2,(sizeCount hj).2] at e
    exact e
  apply Triad.numbers (fun i => c.index (phase i)) _ _ (fun i _ => c.below _)
  intro i j a b d
  have e := c.distinct _ _ d
  apply Classical.byContradiction
  intro h
  have z := (test i j (by omega) (by omega)).mpr h
  rw [e] at z
  exact (test j j (by omega) (by omega)).mp z rfl

def installed (xs ys : Bits) := patch ys.length (copied xs ys)

theorem sourceBound (c : Count S) (init : S) (step : S → Bool → S) (flag : S → Bool)
    (n : Nat)
    (ok : ∀ u v : Bits, u.length=n → v.length=n →
      (flag ((pair u v).foldl step init)=true ↔ Reaches (CTS.initial program (pair u v)))) :
    n+1≤c.size := by
  apply boundaryBound c init step flag n (fun u => literalField u++frame (some false))
    (fun v => literalField v++frame none)
  intro u v a b
  rw [List.append_assoc]
  exact (ok u v a b).trans (weights u v)

theorem patchBound (c : Count S) (init : S) (step : S → Bool → S) (flag : S → Bool)
    (n : Nat)
    (ok : ∀ u v : Bits, u.length=n → v.length=n →
      (flag ((installed u v).foldl step init)=true ↔ detector.eventually (pairRow u v))) :
    n+1≤c.size := by
  apply boundaryBound c init step flag n (fun v => westHalf n n (v.map (!·))) (eastHalf n n)
  intro v u b a
  have e := (ok u v a b).trans ((reports u v).symm.trans (weights u v))
  rw [installed,copied,partition,List.length_map,a,b] at e
  exact e.trans ne_comm

theorem patchHard {L : Bits → Prop} (ok : ∀ u v, L (installed u v) ↔
    detector.eventually (pairRow u v)) : ¬regular L := by
  rintro ⟨S,⟨c⟩,init,step,flag,h⟩
  have := patchBound c init step flag c.size
    (fun u v _ _ => (h _).trans (ok u v))
  omega

end Rule30.SparseTag
