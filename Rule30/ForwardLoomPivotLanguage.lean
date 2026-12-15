import Rule30.ForwardLoomPivotSource
import Rule30.CompassBellCrestGridSeparate

/-! At a single length, the possible middle words must all
induce distinct transformations of a separating automaton. -/
namespace Rule30.ForwardLoom.Pivot
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid (tableCount)

def sample (n i : Nat) : Bits := List.replicate (count n i) (false,false)
theorem canonical (n i : Nat) : valid n i (sample n i) := List.length_replicate

theorem nonregular (cut : Nat) {L : Word → Prop}
    (labels : ∀n,cut≤n → ∀i≤n,∀j≤i,L (input n i j (sample n i)) ↔ j=i) :
    ¬regular L := by
  rintro ⟨S,⟨c⟩,x,step,flag,r⟩
  obtain ⟨f⟩ := tableCount c x
  let n := f.size+cut
  let effect (j : Nat) (a : S) := (core n j).foldl step a
  have split (j i : Nat) (l : i<f.size+1) (b : j<i) (e : effect j=effect i) : False := by
    have h := labels n (by unfold n;omega) i (by unfold n;omega)
    have p := (r _).mpr ((h i (Nat.le_refl _)).mpr rfl)
    have g : (input n i j (sample n i)).foldl step x=
        (input n i i (sample n i)).foldl step x := by
      simp only [input,tail,List.foldl_append]
      exact congrArg (fun y => (endRun i).foldl step y)
        (congrFun e ((pre (sample n i)).foldl step x))
    rw [←g] at p
    exact Nat.ne_of_lt b ((h j (Nat.le_of_lt b)).mp ((r _).mp p))
  suffices f.size+1≤f.size by omega
  apply Rotor.Front.Pair.Compass.Triad.numbers (fun i => f.index (effect i))
    _ _ (fun _ _ => f.below _)
  intro i j a b h
  have e := f.distinct _ _ h
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (split _ _ b l e)
  · exact l
  exact False.elim (split _ _ a l e.symm)

theorem hard : ¬regular Spark.Source.stops :=
  nonregular 0 (fun n _ i l _ b => classification n (canonical n i) l b)

end Rule30.ForwardLoom.Pivot
