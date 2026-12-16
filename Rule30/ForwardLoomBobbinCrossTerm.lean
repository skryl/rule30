import Rule30.ForwardLoomBobbinCrossPacket

/-! A term uses two records per operand in the order A,B,¬A,¬B.
At the second sweep it writes 42333 on a match, 33333 otherwise.
A row with at most one matching term has only two possible residuals,
independent of its length and the location of the match. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Cross
open Action (act below)
open Switch (Holds)
open Release (data rev)
set_option Elab.async false

abbrev Pair := Bool × Bool
abbrev Row := List Pair
def hit (x : Pair) := !x.1 && x.2
def hits (xs : Row) := xs.countP hit
def found (xs : Row) := decide (hits xs=1)

def term (p : Bool) (x : Pair) : Tape :=
  [data x.1,data x.2,rev p 1,rev p 1,rev p 1,data (!x.1),data (!x.2),rev p 2,rev p 2,rev p 2]

def deck (p : Bool) (xs : Row) := xs.flatMap (term p)
def mark (x : Pair) : Tape := if hit x then [4,2,3,3,3] else [3,3,3,3,3]
def marks (xs : Row) := xs.flatMap mark
def core (xs : Row) : Tape := [1,1]++deck false xs++[2,2,1,1,1,3,3,3,3]

theorem termAt (x : Pair) : Holds [1,2] (term false x) (mark x) := by
  apply Scale.pass.sound
  rcases x with ⟨a,b⟩
  decide +revert +kernel

theorem deckAt (xs : Row) : Holds [1,2] (deck false xs) (marks xs) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => exact (termAt x).append ih

theorem written (xs : Row) :
    act (core xs) [1,0]=[0,0] ∧ below (core xs) [1,0]=marks xs++[3,3] := by
  have e := deckAt xs
  rw [core,Action.append,Action.append,Action.below.product,Action.below.product,Action.append,
    show act [1,1] [1,0]=[1,2] from rfl,e.1,e.2]
  exact ⟨rfl,rfl⟩

theorem hits.cons (x : Pair) (xs : Row) : hits (x::xs)=hits xs+(hit x).toNat := by
  rw [hits,List.countP_cons]
  cases hit x <;> rfl

theorem clear (q : Digit) (xs : Row) (h : hits xs=0) : send q (marks xs)=⟨q,[]⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [hits.cons] at h
    have z : hit x=false := by cases e : hit x <;> simp [e] at h ⊢
    have e : ∀r : Digit,send r [3,3,3,3,3]=⟨r,[]⟩ := by decide +kernel
    rw [marks,List.flatMap_cons,←marks,mark,z,if_neg (by decide),send.append,e]
    exact ih (by omega)

theorem once (xs : Row) (h : hits xs=1) : send 0 (marks xs)=⟨3,[2,3,1]⟩ := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [hits.cons] at h
    rw [marks,List.flatMap_cons,←marks,send.append,mark]
    cases e : hit x
    · rw [if_neg (by decide)]
      rw [e] at h
      exact ih h
    rw [if_pos rfl]
    rw [e] at h
    have p : hits xs=0 := by simp at h;exact h
    change pre [2,3,1] (send 3 (marks xs))=_
    rw [clear _ _ p];rfl

def response (b : Bool) : State := if b then ⟨0,[2,3,1]⟩ else ⟨2,[]⟩

theorem next (xs : Row) (h : hits xs≤1) :
    send 0 (marks xs++[3,3])=response (found xs) := by
  rw [send.append,found]
  rcases (show hits xs=0 ∨ hits xs=1 by omega) with v|v
  · rw [clear _ _ v,v];rfl
  rw [once _ v,v];rfl

theorem controls (xs : Row) (h : hits xs≤1) :
    let b := found xs
    0::act (core xs) (path b)=arriving b++[cursor b] ∧ below (core xs) (path b)=[] := by
  obtain ⟨a,r⟩ := written xs
  have w (b : Bool) : path b=[1,0]++(0::trail b) := rfl
  dsimp only
  rw [w,Action.extend,Action.below.append,a,r,act,below,next xs h]
  cases found xs <;> exact ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Cross
