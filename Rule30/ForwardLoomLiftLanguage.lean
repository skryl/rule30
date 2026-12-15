import Rule30.ForwardLoomLiftHistory

/-! Unbounded comparisons remain available at any prescribed
generation depth. The delayed leading bit controls every tie. -/
namespace Rule30.SparseTag.Lift
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state)
open Duel (terms)

def field (m n : Nat) := Books.body (terms m n) []
def left (d m : Nat) := inputs (raise d
  (some false::(letters (units (m+1))++[some false])))
def right (d n : Nat) := inputs (raise d (closed (units n)))

variable (d m n : Nat) (b : Bool)

theorem splitInputs :
    raw d (field m n) false=left d m++right d n := by
  have e : Books.line (field m n) false=
      (some false::(letters (units (m+1))++[some false]))++closed (units n) := by
    simp [field,Books.body,Books.suffix,Books.line,Duel.tag,Books.tail,closed,terms,body,letters]
  rw [raw,e,spread,left,right]
  exact List.flatMap_append

theorem equality : Books.charge (field m n)=0 ↔ m=n := by
  rw [field,Books.exact]
  simp only [zero,List.forall_mem_cons,Duel.value,List.not_mem_nil,false_implies,
    forall_const,and_true]
  omega

theorem decides :
    detector.eventually (code.row (raw d (field m n) b)) ↔ m≠n ∨ b=true := by
  rw [encoded,result,ne_eq,equality]

theorem nonregular {L : Bits → Prop} (h : ∀i j,
    L (raw d (field i j) false) ↔ detector.eventually (code.row (raw d (field i j) false))) :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular L := by
  rintro ⟨S,⟨states⟩,init,step,flag,ok⟩
  let pos (i : Nat) := (left d i).foldl step init
  have test (i j : Nat) : flag ((right d j).foldl step (pos i))=true ↔ i≠j := by
    rw [show (right d j).foldl step (pos i)=(left d i++right d j).foldl step init
      by rw [List.foldl_append],ok,←splitInputs,h,decides]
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

theorem late (xs : Line) :
    let w := raw d xs true
    let c := clock d xs true
    let i := index d xs
    let y := state program w i
    Mark y ∧ (∀ j<i,¬Mark (state program w j)) ∧
      c.parse (c.row (age d xs)) (3*i) y.tape=true ∧
      detector.eventually (code.row w) ∧
      (detector.eventually (edit d xs true) ↔ Books.charge xs≠0) := by
  dsimp only
  refine ⟨(marked d xs true).mpr rfl,(complete d xs true).2,?_,?_,?_⟩
  · rw [generated]
    exact (parse d xs true _ _).mpr ⟨rfl,rfl,rfl⟩
  · rw [encoded,result];simp
  rw [intervention];simp

end Rule30.SparseTag.Lift
