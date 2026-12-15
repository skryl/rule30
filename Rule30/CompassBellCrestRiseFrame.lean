import Rule30.CompassBellCrestRisePath

/-!
Direct reconstruction of a padded frame on live input words.
No source step or intermediate frame appears in this readout.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
open Pulse (Word)
open Plan (Target)
open Padded (span)

def recover (v : Word) (d : Nat) : target.Frame :=
  ⟨phase false, List.ofFn fun i : Fin (span target v d) => strip (path v d i.val)⟩

variable {w : Word} {d : Nat}

theorem node (h : Ready w d) (i : Nat) :
    (tagged (current w d))[i]?.getD none=path (seed w) d i := by
  induction d generalizing i with
  | zero => exact beginAt _ _
  | succ d ih =>
    rw [transfer h,lookup,path,ih (fun j l => h j (by omega))]

theorem cell (h : Ready w d) (i : Nat) :
    (current w d).cells[i]?.getD none=strip (path (seed w) d i) := by
  rw [←node h i]
  let s := current w d
  have g : s.cells[i]?=(tagged s)[i]?.map strip := by
    rw [←List.getElem?_map,tagged,erased]
  change s.cells[i]?.getD none=strip ((tagged s)[i]?.getD none)
  rw [g]
  cases (tagged s)[i]? <;> rfl

theorem correct (h : Ready w d) : recover (seed w) d=current w d := by
  obtain ⟨_,b,_⟩ := checkpoint h
  have u : (recover (seed w) d).cells=(current w d).cells := by
    apply List.ext_getElem (by simp only [recover,List.length_ofFn,current,Padded.width])
    intro i _ l
    have g := cell h i
    rw [List.getElem?_eq_getElem l] at g
    simp only [recover,List.getElem_ofFn]
    exact g.symm
  change Target.Frame.mk (phase false) (recover (seed w) d).cells=_
  rw [←b.1,u]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
