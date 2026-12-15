import Rule30.CompassBellCrestRibbonSimulation

/-!
The optional isolated marker determines elapsed time once the input
length is known. Until the latest report its left-moving edge and
the blank gap prevent ambiguity between different input lengths.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
open Queue.Flare
open Pulse (Word)
open Relay (geometry capAt endAt End)

variable {w v : Word} {t u : Nat}

theorem marker (w : Word) : End (board w) (endAt (size w)) := by
  have := geometry (size w)
  have r : record w=capAt (size w)+8 := rfl
  have s : size w=w.length+2 := rfl
  refine ⟨by rw [upper _ _ (by omega),decide_eq_true rfl],?_⟩
  intro j l
  rw [upper _ _ (by omega),decide_eq_false (by omega)]

theorem left (j : Int) (lo : record w+↑w.length+↑t≤j) (hi : j≤endAt (size w)-↑t) :
    run (board w) t j=decide (j=endAt (size w)-↑t) := by
  let y : Row := fun i => decide (i=endAt (size w))
  have a : Center.Edge y (endAt (size w)) :=
    ⟨decide_eq_true rfl,fun i g => decide_eq_false (by omega)⟩
  have e : run (board w) t j=run y t j :=
    light_cone (fun i l _ => upper _ _ (by omega))
  rw [e]
  rcases (show j<endAt (size w)-↑t ∨ j=endAt (size w)-↑t by omega) with d|d
  · rw [(a.after t).2 _ d,decide_eq_false (by omega)]
  rw [d,(a.after t).1,decide_eq_true rfl]

theorem separation (h : run (board w) t=run (board v) u) :
    endAt (size w)+↑t=endAt (size v)+↑u := by
  have a := (marker w).moves t
  rw [h] at a
  exact a.unique ((marker v).moves u)

theorem late (h : run (board w) t=run (board v) u) (e : size w<size v) :
    40+572*size w<t := by
  have q := separation h
  have := geometry (size w)
  have r : record w=capAt (size w)+8 := rfl
  have s : size w=w.length+2 := rfl
  have := geometry (size v)
  have r2 : record v=capAt (size v)+8 := rfl
  have s2 : size v=v.length+2 := rfl
  by_cases l : 40+572*size w<t
  · exact l
  let j := endAt (size w)-↑t
  have a := left (w:=w) (t:=t) j (by unfold j;omega) (by unfold j;omega)
  have b := left (w:=v) (t:=u) j (by unfold j;omega) (by unfold j;omega)
  rw [h,b,decide_eq_false (by unfold j;omega),decide_eq_true rfl] at a
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
