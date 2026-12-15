import Rule30.ForwardLoomOffsetSlots

/-! A linear script. Each translated bit contributes four tests.
All register updates are the original signed pulse operations. -/
namespace Rule30.ForwardLoom.Offset
open Weave (Script score value trials)
open Balance (record ledger signed scan footer add emptyFooter)
open SparseTag.Offset (arm block pair)
open SparseTag.Select (opening row)
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)

def word (xs : List Bool) := Select.header++(scan xs++footer xs)

theorem tally (xs : List Bool) (s : Bool) :
    (score (word xs) s:Int)-2*↑xs.length=
      2*signed (value (scan xs) s) (rank (row xs s)) := by
  have h := ledger xs s (opening s)
  have e : (score Select.header s:Int)=2*signed s (opening s) ∧ value Select.header s=s := by
    cases s <;> decide
  have g : rank (row xs s)=xs.foldl
      Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect.put (opening s) := by
    cases s <;> rfl
  rw [word,add,e.2,add,emptyFooter,g]
  omega

theorem shape (xs : List Bool) :
    trials (word xs)=4*xs.length+4 ∧ Scale.flips (word xs)=xs.length := by
  have h := Balance.shape xs
  rw [show word xs=some true::some true::some true::record xs from rfl,
    trials,trials,trials,Scale.flips,Scale.flips,Scale.flips]
  omega

theorem turned (m n : Nat) (s : Bool) :
    value (scan (pair m n)) s=(!s) := by
  have h (r : Nat) (xs : List Bool) (b : Bool) :
      value (scan (arm r++xs)) b=value (scan xs) b := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [arm,List.append_assoc]
      cases b <;> exact ih
  rw [pair,h]
  change value (scan (arm n++[true])) (!s)=_
  rw [h];rfl

theorem margin (m n : Nat) (s : Bool) :
    (score (word (pair m n)) s:Int)-2*↑(SparseTag.Offset.width (m+n))=
      2*signed (!s) (2*((m:Int)+s.toNat-n-1)) := by
  rw [←SparseTag.Offset.count,tally,turned,SparseTag.Offset.value]

theorem verdict (m n : Nat) (s : Bool) :
    score (word (pair m n)) s≠2*SparseTag.Offset.width (m+n) ↔ m+s.toNat≠n+1 := by
  have h := margin m n s
  unfold signed at h
  split at h <;> omega

end Rule30.ForwardLoom.Offset
