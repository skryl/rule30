import Rule30.HiddenTileRestartLoad

/-!
A composition rule for genuine rearming. Only a tied pulse
exposes the next row. The next row may contain another such
test. Any upper continuation beyond the specified edge works.
-/
namespace Rule30.HiddenTile.Restart
open Difference (detector stop gate board)
open Balance (launch)

def Answers (y : Row) (m : Nat) (P : Prop) :=
  ∀ x, Matches x y m → (detector.eventually x ↔ P)

variable {x y : Row} {k m : Nat} {w : List Bool} {P : Prop}

theorem Ready.resume (e : Ready x k w m y) (quiet : Safe y m) (a : Answers y m P) :
    detector.eventually x ↔ w.count true≠k ∨ P := by
  by_cases tied : w.count true=k
  · have z := a _ (e.restart tied)
    simp only [tied,ne_eq,not_true_eq_false,false_or]
    constructor
    · rintro ⟨t,f⟩
      have l := Nat.le_of_not_lt fun h => e.wait tied quiet t h f
      apply z.mp
      refine ⟨t-(stop k w.length+gap m),?_⟩
      rwa [←run_add,Nat.add_sub_of_le l]
    intro p
    obtain ⟨t,f⟩ := z.mpr p
    exact ⟨stop k w.length+gap m+t,by rwa [run_add]⟩
  exact iff_of_true (e.different tied) (.inl tied)

theorem terminal (a : ∀ i, i<launch k w.length+234 → x i=board k w i) :
    detector.eventually x ↔ w.count true≠k := by
  have s := Difference.place k w
  have e := aligned (x:=x) (k:=k) (w:=w) (fun i _ hi => a i hi)
  have l : Difference.Lower x k w.length := by
    intro i
    rw [a _ (by omega)]
    exact Difference.lower k w i
  constructor
  · rintro ⟨t,f⟩ h
    exact Difference.silent e l h t f
  intro h
  by_cases early : w.count true<k
  · exact ⟨_,Difference.earlyHit e early⟩
  exact ⟨_,Difference.lateHit e l (by omega)⟩

theorem previous {b : Int} (a : Past y b) (l : b≤ -22) :
    Past (plant k w m y) (b-4*↑(gap m)-4*↑(stop k w.length)) := by
  have q : Past (mouth m y) (b-4*↑(gap m)) := by
    intro i hi
    rw [mouth,if_pos (by unfold edge;omega)]
    have z := a.underneath (j:= (↑m:Int)-11) (by omega) (pause m) (gap m)
    exact z i hi
  intro i hi
  rw [plant,if_pos (by unfold gate;omega)]
  have z := q.underneath (j:= -14) (by omega) pulse (stop k w.length)
  exact z i hi

end Rule30.HiddenTile.Restart
