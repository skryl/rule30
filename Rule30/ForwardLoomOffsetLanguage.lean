import Rule30.ForwardLoomOffsetDiagnostic

/-! The two operand runs can be compiled independently on
either branch. No finite automaton can agree with the detector
on the true subfamily at any fixed pass depth. -/
namespace Rule30.SparseTag.Offset
open ForwardLoom.Scale (detector)

def prefixRun (d m : Nat) (b : Bool) :=
  inputs (Lift.raise d (Select.lead++(some b::(letters (arm m)++[some false]))))
def suffixRun (d n : Nat) := inputs (Lift.raise d (closed (arm n++[true])))

variable (d m n : Nat) (b : Bool)

theorem separate : raw d m n b=prefixRun d m b++suffixRun d n := by
  have e : Select.line (fields m n) b=
      (Select.lead++(some b::(letters (arm m)++[some false])))++closed (arm n++[true]) := by
    simp [Select.lineEq,fields,Books.tail,closed,pair,letters]
  change inputs (Lift.raise d (Select.line (fields m n) b))=_
  rw [e,Lift.spread,prefixRun,suffixRun]
  exact List.flatMap_append

theorem nonregular {L : Bits → Prop} (h : ∀i j,
    L (raw d i j true) ↔ detector.eventually (code.row (raw d i j true))) :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular L := by
  rintro ⟨S,⟨states⟩,init,step,flag,ok⟩
  let pos (i : Nat) := (prefixRun d i true).foldl step init
  have test (i j : Nat) : flag ((suffixRun d j).foldl step (pos i))=true ↔ i≠j := by
    rw [show (suffixRun d j).foldl step (pos i)=(prefixRun d i true++suffixRun d j).foldl step init
      by rw [List.foldl_append],ok,←separate,h,encoded,result]
    simp
  suffices states.size+1≤states.size by omega
  apply Rotor.Front.Pair.Compass.Triad.numbers (fun i => states.index (pos i)) _ _
    (fun i _ => states.below _)
  intro i j _ _ eq
  have e := states.distinct _ _ eq
  apply Classical.byContradiction
  intro a
  have g := (test i j).mpr a
  rw [e] at g
  exact (test j j).mp g rfl

end Rule30.SparseTag.Offset
