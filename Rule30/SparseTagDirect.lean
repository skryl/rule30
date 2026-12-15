import Rule30.SparseTagLanguage
import Rule30.CompassBellReflectDirect

/-!
Each input bit occupies a single free slot in a 14-command block.
Compare the counts in two fields by one D, followed eventually by E.
Rule 30 receives one literal or complemented copy of each free bit,
one fixed packet per copy. No pairwise products are needed here.
-/
namespace Rule30.SparseTag

open Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect
open Rule30.HiddenTile.Difference (detector nonzero)

theorem single {w x : Bits} (h : Sweep 0 w 0 (stream (closed x)) False) :
    Reaches (CTS.initial program w) ↔ rank x≠0 := by
  change Reaches (atPhase 0 w) ↔ _
  rw [h.whole,false_or]
  have f := signal [x]
  rw [show book [x]=closed x by simp [book]] at f
  change Live 0 (closed x) ↔ _
  rw [f]
  simp [zero]

theorem direct (x : Bits) :
    Reaches (CTS.initial program (inputs (closed x))) ↔
      detector.eventually (nonzero.row (routed x)) := by
  rw [single (load _),signs,HiddenTile.Difference.unequal]

def variableBlock (b : Bool) : Bits :=
  List.replicate 7 false++b::List.replicate 6 false

def literalField (xs : Bits) := xs.flatMap variableBlock

theorem withBit (b : Bool) :
    Sweep 0 (variableBlock b) 0
      (stream (letters (units (if b then 1 else 0)))) False := by
  cases b
  · exact (pass 0 (variableBlock false)).iff (by decide +kernel)
  · exact written (some true)

theorem together {a b : Bits} {xs ys : Line}
    (f : Sweep 0 a 0 (stream xs) False)
    (g : Sweep 0 b 0 (stream ys) False) :
    Sweep 0 (a++b) 0 (stream (xs++ys)) False := by
  rw [stream_append]
  exact (f.join g).iff (by simp)

theorem writeField (xs : Bits) :
    Sweep 0 (literalField xs) 0 (stream (letters (units (xs.count true)))) False := by
  induction xs with
  | nil => exact idle 0
  | cons b bs ih =>
    have e := together (withBit b) ih
    cases b
    · simpa only [literalField,List.flatMap_cons,List.count_cons_of_ne (by decide : false≠true),
        Bool.false_eq_true,if_false,show letters (units 0)=[] from rfl,List.nil_append] using e
    · simpa only [literalField,List.flatMap_cons,List.count_cons_self,if_true,units,letters,
        List.replicate_succ,List.replicate_zero,List.map_cons,List.map_nil,List.cons_append,
        List.nil_append] using e

def pair (xs ys : Bits) :=
  literalField xs++(frame (some false)++(literalField ys++frame none))

theorem produce (xs ys : Bits) :
    Sweep 0 (pair xs ys) 0
      (stream (closed (body (xs.count true) (ys.count true)))) False := by
  have f := together (writeField xs) (together (written (some false))
    (together (writeField ys) (written none)))
  simpa only [pair,closed,letters,body,List.map_append,List.map_cons,
    List.append_assoc,List.cons_append,List.nil_append] using f

theorem weights (xs ys : Bits) :
    Reaches (CTS.initial program (pair xs ys)) ↔ xs.count true≠ys.count true := by
  rw [single (produce xs ys),position]
  omega

def copied (xs ys : Bits) := xs++ys.map (!·)

theorem negativeCount (ys : Bits) :
    (ys.map (!·)).count true+ys.count true=ys.length := by
  induction ys with
  | nil => rfl
  | cons b bs ih => cases b <;> simp at * <;> omega

def pairRow (xs ys : Bits) :=
  (HiddenTile.Difference.code ys.length).row (copied xs ys)

theorem reports (xs ys : Bits) :
    Reaches (CTS.initial program (pair xs ys)) ↔ detector.eventually (pairRow xs ys) := by
  have e := negativeCount ys
  rw [pairRow,HiddenTile.Difference.correct,weights,copied,List.count_append]
  omega

theorem firstReport (xs ys : Bits) (t : Nat) :
    HiddenTile.Difference.firstAt (pairRow xs ys) t ↔
      (xs.count true<ys.count true ∧
        t=1224+7140*(xs.length+ys.length)+1326*(xs.count true+(ys.length-ys.count true))) ∨
      (ys.count true<xs.count true ∧ t=1274+7140*(xs.length+ys.length)+1326*ys.length) := by
  have e := negativeCount ys
  rw [pairRow,HiddenTile.Difference.reading,HiddenTile.Balance.arrival,
    HiddenTile.Difference.stop,copied,List.count_append,List.length_append,List.length_map]
  omega

theorem family (xs ys : Bits) :
    HiddenTile.Balance.detector.eventually (code.row (pair xs ys)) ↔
      detector.eventually (pairRow xs ys) :=
  (correct _).symm.trans (reports xs ys)

end Rule30.SparseTag
