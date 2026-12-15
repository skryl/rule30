import Rule30.CompassBellApertureGeneration
import Rule30.CompassRingColorUpper

/-!
Every fixed number of extra regenerations still gives a nonregular
marked language, even if both low bits are fixed to zero. A common
right half distinguishes any two left halves.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits
open Ring.Peak

theorem nonregular (h : Nat) {L : Bits → Prop}
    (labels : ∀ m n, L (tape h m n false false) ↔ Reaches (source h m n false false)) :
    ¬Color.regular L := by
  rintro ⟨S,⟨count⟩,init,step,flag,ok⟩
  let pos (m : Nat) := (half h m false gap).foldl step init
  have test (m n : Nat) : flag ((half h n false stop).foldl step (pos m))=true ↔ m≠n := by
    rw [show (half h n false stop).foldl step (pos m)=(tape h m n false false).foldl step init
      by rw [tape,List.foldl_append],ok,labels,verdict]
    simp
  suffices count.size+1≤count.size by omega
  apply Triad.numbers (fun i => count.index (pos i)) _ _ (fun i _ => count.below _)
  intro i j _ _ eq
  have e := count.distinct _ _ eq
  apply Classical.byContradiction
  intro h
  have b := (test i j).mpr h
  rw [e] at b
  exact (test j j).mp b rfl

theorem markedNonregular : ¬Color.regular (fun w => Reaches (start w)) :=
  nonregular 0 (fun _ _ => Iff.rfl)

theorem no_color (h : Nat) {L : Bits → Prop}
    (labels : ∀ m n, L (tape h m n false false) ↔ Reaches (source h m n false false)) :
    ¬Color.observable L :=
  fun a => nonregular h labels (Color.upper a)

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits
