import Rule30.SparseTagAlarm
import Rule30.CompassRingColorUpper

/-!
The literal tape language is not regular. The open input domain
contains all strings which write U^m D U^n E on their first pass.
A word in this subset reaches a mark exactly when m and n differ.
-/
namespace Rule30.SparseTag

open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

def frame (x : Token) : Bits :=
  let j : Nat := match x with
    | some true => 7
    | some false => 1
    | none => 10
  List.replicate j false++[true]++List.replicate (13-j) false

def inputs (xs : Line) := xs.flatMap frame

theorem written (x : Token) : Sweep 0 (frame x) 0 (stream [x]) False := by
  cases x with
  | none => exact (pass 0 (frame none)).iff (by decide +kernel)
  | some b => cases b <;> exact (pass 0 (frame _)).iff (by decide +kernel)

theorem load (xs : Line) : Sweep 0 (inputs xs) 0 (stream xs) False := by
  induction xs with
  | nil => exact idle 0
  | cons x xs ih =>
    have e := (written x).join ih
    rw [show x::xs=[x]++xs from rfl,stream_append,inputs,List.flatMap_append]
    simpa only [inputs,List.flatMap_cons,List.flatMap_nil,List.append_nil,false_or] using e

def units (m : Nat) := List.replicate m true
def body (m n : Nat) := units m++false::units n
def left (m : Nat) := inputs (letters (units m)++[some false])
def right (n : Nat) := inputs (closed (units n))


theorem drop (m : Nat) (z : Int) : (units m).foldl put z=z-(m:Int) := by
  induction m generalizing z with
  | zero => simp [units]
  | succ m ih =>
    rw [show units (m+1)=true::units m from rfl,List.foldl_cons,ih]
    simp [put]
    omega

theorem position (m n : Nat) : rank (body m n)=(m:Int)-n := by
  rw [rank,body,List.foldl_append,drop,List.foldl_cons,drop]
  simp [put]
  omega

theorem separate (m n : Nat) :
    Reaches (CTS.initial program (left m++right n)) ↔ m≠n := by
  have e : left m++right n=inputs (closed (body m n)) := by
    simp only [left,right,closed,letters,body,List.map_append,List.map_cons,
      List.append_assoc,List.cons_append,List.nil_append,inputs,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [e,show CTS.initial _ _=atPhase 0 (inputs (closed (body m n))) from rfl,
      (load _).whole,false_or]
  have f := signal [body m n]
  rw [show book [body m n]=closed (body m n) by simp [book]] at f
  rw [←show Live 0 (closed (body m n))=Reaches (atPhase 0 (stream (closed _))) from rfl,f]
  simp [zero,position]
  omega


theorem nonregular {L : Bits → Prop}
    (labels : ∀ m n, L (left m++right n) ↔
      Reaches (CTS.initial program (left m++right n))) :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular L := by
  rintro ⟨S,⟨states⟩,init,step,flag,ok⟩
  let pos (m : Nat) := (left m).foldl step init
  have test (m n : Nat) : flag ((right n).foldl step (pos m))=true ↔ m≠n := by
    rw [show (right n).foldl step (pos m)=(left m++right n).foldl step init
      by rw [List.foldl_append],ok,labels,separate]
  suffices states.size+1≤states.size by omega
  apply Rotor.Front.Pair.Compass.Triad.numbers (fun i => states.index (pos i)) _ _
    (fun i _ => states.below _)
  intro i j _ _ eq
  have e := states.distinct _ _ eq
  apply Classical.byContradiction
  intro h
  have b := (test i j).mpr h
  rw [e] at b
  exact (test j j).mp b rfl


theorem source_not_regular :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular
      (fun w => Reaches (CTS.initial program w)) :=
  nonregular (fun _ _ => Iff.rfl)

theorem alarm_not_regular :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular
      (fun w => HiddenTile.Balance.detector.eventually (code.row w)) :=
  nonregular (fun _ _ => (correct _).symm)

end Rule30.SparseTag
