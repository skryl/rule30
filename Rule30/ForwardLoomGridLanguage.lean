import Rule30.ForwardLoomGridParse
import Rule30.CompassBellCrestGridSeparate

/-! At a single length, the possible middle words must all
induce distinct transformations of a separating automaton. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid (tableCount)


theorem nonregular (cut : Nat) {L : Word → Prop}
    (labels : ∀n,cut≤n → ∀i≤n,∀j≤n,L (input n i j) ↔ j=i) :
    ¬regular L := by
  rintro ⟨S,⟨c⟩,x,step,flag,r⟩
  obtain ⟨f⟩ := tableCount c x
  let n := f.size+cut
  let effect (j : Nat) (a : S) := (core n j).foldl step a
  have split (j i : Nat) (l : i<f.size+1) (b : j<i) (e : effect j=effect i) : False := by
    have h := labels n (by unfold n;omega) i (by unfold n;omega)
    have p := (r _).mpr ((h i (by unfold n;omega)).mpr rfl)
    have g : (input n i j).foldl step x=
        (input n i i).foldl step x := by
      simp only [List.append_assoc,input,batch,List.foldl_append]
      exact congrArg (fun y => (endRun n i).foldl step y)
        (congrFun e ((edge n i).foldl step x))
    rw [←g] at p
    exact Nat.ne_of_lt b ((h j (by unfold n;omega)).mp ((r _).mp p))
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
  nonregular 0 (fun n _ _ l _ b => classification n l b)

end Rule30.ForwardLoom.Grid
