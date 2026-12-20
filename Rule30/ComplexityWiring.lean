import Rule30.ComplexityBoard
import Rule30.ComplexityFormula

/-!
An explicit input projection. Each site is either constant or a Boolean
function of one preselected input bit. Equal-width blocks guarantee
that earlier decisions cannot move any later choice of variable.
-/
namespace Rule30.Complexity.Balanced
open Actions
open Actions.Gate
open Pulse.Five (Formula)
open Two.Barrington (Cycle target)
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option Elab.async false
variable {α : Type}

inductive Wire (α : Type)
  | constant (b : Bool)
  | variableAt (key : α) (low high : Bool)
  deriving Repr, DecidableEq

def Wire.read (v : α → Bool) : Wire α → Bool
  | .constant b => b
  | .variableAt k lo hi => if v k then hi else lo

def frame (p : Script α) (v : α → Bool) : Row := board (issue v p)

theorem issue_append (v : α → Bool) (u w : Script α) :
    issue v (u++w)=issue v u++issue v w := by rw [issue,List.flatMap_append];rfl

theorem inBlock (s : Slot α) (u w : Script α) (z : Int)
    (l : -↑(12+20440*u.length+20440:Nat)<z) (r : z≤ -↑(12+20440*u.length:Nat))
    {v v' : α → Bool} (e : select v s=select v' s) :
    frame (u++s::w) v z=frame (u++s::w) v' z := by
  have h (a : α → Bool) : issue a (u++s::w)=
      issue a u++block (select a s)++issue a w := by
    rw [issue_append,List.append_assoc]
    simp [issue]
  rw [frame,frame,h v,h v',e]
  apply board_local
  · rw [(cost v u 0).1,(cost v' u 0).1]
  · rwa [(cost v u 0).1,(balance _ 0).1]
  rwa [(cost v u 0).1]

def index (z : Int) := ((-z).toNat-12)/20440

def key (p : Script α) (z : Int) : Option α :=
  if h : z≤ -12 ∧ index z<p.length then
    match p[index z].1 with
    | .fixed => none
    | .test x _ => some x
  else none

theorem localCell (p : Script α) (z : Int) (a b : α → Bool)
    (same : ∀k,key p z=some k → a k=b k) : frame p a z=frame p b z := by
  by_cases q : z≤ -12
  · by_cases d : index z<p.length
    · have t : p.take (index z)++p[index z]::p.drop (index z+1)=p := by
        rw [List.getElem_cons_drop d,List.take_append_drop]
      have l : (p.take (index z)).length=index z := by
        rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt d)]
      have e : select a p[index z]=select b p[index z] := by
        rw [select,select]
        cases g : p[index z].1 with
        | fixed => rfl
        | test x inv =>
          have w := same x (by simp [key,q,d,g])
          rw [enabled,enabled,w]
      have u := inBlock p[index z] (p.take (index z)) (p.drop (index z+1)) z
        (by rw [l];unfold index;omega) (by rw [l];unfold index;omega) e
      rwa [t] at u
    have g (v : α → Bool) : frame p v z=false := by
      apply outside
      rw [(cost v p 0).1]
      unfold index at d
      omega
    rw [g,g]
  rw [frame,frame,fixed (issue a p) z (by omega),fixed (issue b p) z (by omega)]

def wire (p : Script α) (z : Int) : Wire α :=
  match key p z with
  | none => .constant (frame p (fun _=>false) z)
  | some k => .variableAt k (frame p (fun _=>false) z) (frame p (fun _=>true) z)

theorem read (p : Script α) (a : α → Bool) (z : Int) :
    (wire p z).read a=frame p a z := by
  unfold wire
  cases h : key p z with
  | none => exact localCell p z _ _ (by simp [h])
  | some k =>
    rw [Wire.read]
    split <;> apply localCell <;> intro j e <;> rw [h] at e <;>
      cases Option.some.inj e <;> simp_all

theorem signed (p : Script α) (z : Int) :
    (∃b, ∀a,frame p a z=b) ∨ (∃k neg, ∀a,frame p a z=(a k ^^ neg)) := by
  have t (a : α → Bool) := (read p a z).symm
  cases c : wire p z with
  | constant b => exact Or.inl ⟨b,fun a=> by rw [t a,c];rfl⟩
  | variableAt k l h =>
    cases l <;> cases h
    · exact Or.inl ⟨false,fun a=>by rw [t a,c,Wire.read];simp⟩
    · exact Or.inr ⟨k,false,fun a=>by rw [t a,c,Wire.read];simp⟩
    · exact Or.inr ⟨k,true,fun a=>by rw [t a,c,Wire.read];simp⟩
    · exact Or.inl ⟨true,fun a=>by rw [t a,c,Wire.read];simp⟩

theorem finite (p : Script α) (a : α → Bool) (z : Int)
    (h : z≤ -↑(12+20440*p.length:Nat) ∨ 0<z) :
    frame p a z=false := outside _ _ (by rwa [(cost a p 0).1])

end Rule30.Complexity.Balanced
