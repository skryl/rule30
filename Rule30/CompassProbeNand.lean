import Rule30.CompassProbeReturn

/-!
A NAND at an arbitrary scan address controls a later XOR with an
independent bit. The input includes spacers compiled to make E zero
and the operand F literal at the output of the nonlinear write.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe.Nand
open Ruler
open Arithmetic (Tape Transform Unitriangular Agree iterate)
open Odometer (blank)

def mixed (d : Nat) : Transform := fun v i =>
  if i≤d+3 then v i else view (finish d) v i

theorem mixed.law (d : Nat) : Unitriangular (mixed d) := by
  intro u v i p
  rw [mixed,mixed]
  split
  · rfl
  exact Probe.view.law _ _ _ _ p

def fields (d : Nat) (a b f : Bool) : Tape := fun i =>
  if i<d then false else if i=d then true else
  let bit := if i=d+1 then (if a then !label d else label d)
    else if i=d+2 then b
    else if i=d+3 then mode (loc d)
    else if i=d+4 then false else f
  label i ^^ bit

def program (d : Nat) (a b f : Bool) :=
  word (iterate (mixed d) (2^(d+6)-1) (fields d a b f)) (d+6)

theorem loaded (d : Nat) (a b f : Bool) :
    Agree (d+6) (mixed d (input (program d a b f))) (fields d a b f) := by
  let u := fields d a b f
  have p : Agree (d+6) (input (program d a b f)) (iterate (mixed d) (2^(d+6)-1) u) := by
    intro i hi
    rw [input,List.getElem?_eq_getElem (by simp [program,word];omega)]
    simp only [Option.getD_some,program,word,List.getElem_ofFn,u]
  have q := (mixed.law d).preserve p
  have e := (mixed.law d).exponent (d+6) u
  have l : 2^(d+6)-1+1=2^(d+6) := by have := Nat.two_pow_pos (d+6);omega
  intro i hi
  refine (q i hi).trans ?_
  have r : iterate (mixed d) (2^(d+6)-1+1) u i=u i := by rw [l];exact e _ hi
  exact r

structure Inputs (x : Row) (d : Nat) (a b f : Bool) : Prop where
  ready : Ready x
  lead : Lead x d
  left : x (loc (d+1))=(if a then !label d else label d)
  right : x (loc (d+2))=b
  preset : x (loc (d+3))=mode (loc d)
  clear : frame x (finish d) (loc (d+4))=false
  operand : frame x (finish d) (loc (d+5))=f

theorem prepare (d : Nat) (a b f : Bool) :
    Inputs (code.row (program d a b f)) d a b f := by
  rw [encoded]
  let u := input (program d a b f)
  have p : Agree (d+6) (mixed d u) (fields d a b f) := loaded d a b f
  have high (i : Nat) (l : i≤d+3) : u i=fields d a b f i := by
    have h := p i (by omega)
    rwa [mixed,if_pos l] at h
  have g : Lead (put u) d := by
    apply frontAt
    · intro i l
      rw [high i (by omega),fields,if_pos l]
      rfl
    rw [high d (by omega),fields,if_neg (by omega),if_pos rfl]
  have q (i : Nat) (lo : d+3<i) (hi : i≤d+5) :
      (frame (put u) (finish d) (loc i) ^^ label i)=fields d a b f i := by
    have r := p i (by omega)
    rw [mixed,if_neg (by omega)] at r
    exact r
  change Inputs (put u) d a b f
  refine ⟨put.ready _,g,?_,?_,?_,?_,?_⟩
  · rw [put.at,high _ (by omega),fields,if_neg (by omega),if_neg (by omega),if_pos rfl]
    exact (show ∀ m n : Bool, (m ^^ (m ^^ n))=n by decide) _ _
  · rw [put.at,high _ (by omega),fields,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos rfl]
    exact (show ∀ m n : Bool, (m ^^ (m ^^ n))=n by decide) _ _
  · rw [put.at,high _ (by omega),fields,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_pos rfl]
    exact (show ∀ m n : Bool, (m ^^ (m ^^ n))=n by decide) _ _
  · have z := q (d+4) (by omega) (by omega)
    rw [fields,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos rfl] at z
    exact (show ∀ p m n : Bool, (p ^^ m)=(m ^^ n) → p=n by decide) _ _ _ z
  have z := q (d+5) (by omega) (by omega)
  rw [fields,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega)] at z
  exact (show ∀ p m n : Bool, (p ^^ m)=(m ^^ n) → p=n by decide) _ _ _ z

variable {x : Row} {d : Nat} {a b f : Bool}

theorem Inputs.answer (p : Inputs x d a b f) : value x d=(!(a && b)) := by
  rw [value,p.lead.mark,p.left,p.right,p.preset]
  exact (show ∀ m r a b : Bool,
    compute m (!r) (if a then !r else r) b m=(!(a && b)) by decide) _ _ _ _

theorem Inputs.use (p : Inputs x d a b f) (k : Nat) :
    let t := finish d+period d*k
    frame x (finish d) (loc (d+3))=(!(a && b)) ∧
    frame x t (loc (d+3))=(!(a && b)) ∧
    frame x t (loc (d+5))=f ∧
    frame x (t+1) (loc (d+5))=(f ^^ (!(a && b))) := by
  obtain ⟨i,_,j,l⟩ := p.lead.repeated p.ready k
  rw [p.answer] at i
  rw [p.operand] at j
  rw [p.answer,p.operand,p.clear,Bool.or_false] at l
  exact ⟨p.lead.logic.trans p.answer,i,j,l⟩

theorem Inputs.test (p : Inputs x d a b f) (k : Nat) :
    let y := Switch.flip (frame x (finish d)) (loc (d+3))
    let t := period d*k
    frame y t (loc (d+3))=(a && b) ∧ frame y t (loc (d+5))=f ∧
      frame y (t+1) (loc (d+5))=(f ^^ (a && b)) := by
  obtain ⟨i,_,j,l⟩ := p.lead.edited p.ready k
  rw [p.answer,Bool.not_not] at i
  rw [p.operand] at j
  rw [p.answer,p.operand,p.clear,Bool.not_not,Bool.or_false] at l
  exact ⟨i,j,l⟩

end Rule30.Rotor.Front.Pair.Compass.Probe.Nand
