import Rule30.HiddenTileCurtainSigns
import Rule30.SparseTagSpace
import Rule30.SparseTagLanguage

/-!
One physical comparison per orientation of each nonempty sign field.
No comparison result, count or pairwise expansion is used to set up the
row. Each comparison after the first is loaded by ordinary evolution.
-/
namespace Rule30.SparseTag.Linear

open HiddenTile.Curtain (detector signed)

def code : Encoding := signed questions

theorem correct (w : Bits) :
    Reaches (CTS.initial program w) ↔ detector.eventually (code.row w) := by
  rw [code,HiddenTile.Curtain.detects,answer,data,any]
  rfl

theorem total (w : Bits) : (questions w).flatten.length ≤ 4*w.length+1 := by
  have a := Preview.moreSize (scan 0 w).phase (scan 0 w).queue
  have e := size 0 w
  have t : Preview.total (questions w)≤4*w.length+1 := by
    simp only [questions,Preview.addSize,Preview.literals]
    omega
  simpa only [Preview.total,List.flatMap_id] using t

theorem space (w : Bits) :
    (code.data w).length≤220519+880000*w.length := by
  have s := HiddenTile.Curtain.space questions w
  have u := total w
  unfold code
  omega

theorem nonregular :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular
      (fun w => detector.eventually (code.row w)) :=
  SparseTag.nonregular (fun _ _ => (correct _).symm)

end Rule30.SparseTag.Linear
