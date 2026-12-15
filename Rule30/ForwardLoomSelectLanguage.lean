import Rule30.ForwardLoomSelectPhysical

/-! The same generated U can make either outcome. It can
suppress a future mark in one context and enable it in another. -/
namespace Rule30.SparseTag.Select
open ForwardLoom.Scale (detector)

variable (d : Nat) (xs : Line) (b : Bool)

theorem swapped :
    detector.eventually (edit d xs b) ↔ Reaches (CTS.initial program (raw d xs (!b))) := by
  rw [intervention,source]

theorem either : detector.eventually (start d xs false) ∨
    detector.eventually (start d xs true) := by
  rw [result,result]
  exact separate _

def field (m n : Nat) := Books.body (body m n) []

theorem choice (m n : Nat) :
    charge (field m n) b=0 ↔ m+2*b.toNat=n+1 := by
  rw [field,exact]
  simp only [zero,List.forall_mem_cons,position,List.not_mem_nil,false_implies,forall_const,and_true]
  omega

theorem decides (m n : Nat) :
    detector.eventually (code.row (raw d (field m n) b)) ↔ m+2*b.toNat≠n+1 := by
  rw [encoded,result,ne_eq,choice]

theorem rise (n : Nat) :
    detector.eventually (start d (field (n+1) n) b) ↔ b=true := by
  rw [result,ne_eq,choice]
  cases b <;> simp

theorem fall (n : Nat) :
    detector.eventually (start d (field n (n+1)) b) ↔ b=false := by
  rw [result,ne_eq,choice]
  cases b <;> simp <;> omega

theorem bothDirections (n : Nat) :
    (detector.eventually (start d (field (n+1) n) b) ↔ b=true) ∧
    (detector.eventually (edit d (field (n+1) n) b) ↔ b=false) ∧
    (detector.eventually (start d (field n (n+1)) b) ↔ b=false) ∧
    (detector.eventually (edit d (field n (n+1)) b) ↔ b=true) := by
  refine ⟨rise ..,?_,fall ..,?_⟩
  · rw [intervention,←result d _ _,rise];simp
  rw [intervention,←result d _ _,fall];simp

def left (d m : Nat) := inputs (Lift.raise d
  (lead++(some false::(letters (units (m+1))++[some false]))))

theorem splitInputs (m n : Nat) :
    raw d (field (m+1) n) false=left d m++Lift.right d n := by
  have e : line (field (m+1) n) false=
      (lead++(some false::(letters (units (m+1))++[some false])))++closed (units n) := by
    simp [lineEq,field,Books.body,Books.suffix,Books.tail,closed,body,letters]
  change inputs (Lift.raise d (line _ _))=_
  rw [e,Lift.spread,left,Lift.right]
  exact List.flatMap_append

theorem nonregular {L : Bits → Prop} (h : ∀i j,
    L (raw d (field i j) false) ↔ detector.eventually (code.row (raw d (field i j) false))) :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular L := by
  rintro ⟨S,⟨states⟩,init,step,flag,ok⟩
  let pos (i : Nat) := (left d i).foldl step init
  have test (i j : Nat) : flag ((Lift.right d j).foldl step (pos i))=true ↔ i≠j := by
    rw [show (Lift.right d j).foldl step (pos i)=(left d i++Lift.right d j).foldl step init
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

end Rule30.SparseTag.Select
