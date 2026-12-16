import Rule30.CopperGuardFieldTime

/-!
The generated OR appears first at V+1. It is read again
every fifth command up to a common rank and beyond. Every
high copy writes P, and every low copy skips the write.
-/
namespace Rule30.Copper.GuardField
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick)
open ForwardLoom.Bobbin (source X Y copies)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)
open GuardBobbin (Q zeros blocks five)

open ForwardLoom.Bobbin (P)
open HiddenTile.Ivy.Fifo (table takeOne)

def flag (x : Word) := x.contains true
def skip (y : Word) := 4*(y.length-y.count true)

theorem falseFlag (x : Word) : flag x=false ↔ true∉x := by simp [flag]
theorem trueFlag (x : Word) : flag x=true ↔ true∈x := by simp [flag]

theorem rank (n : Nat) (x y : Word) :
    J n x.length y.length=V n x y+(5*skip y+1) := by
  have := List.count_le_length (a:=true) (l:=y)
  unfold J V skip noise C
  omega

theorem room (n : Nat) (x y : Word) :
    J n x.length y.length+5*(y.length+4)+2<F n x y := by
  have := List.count_le_length (a:=true) (l:=y)
  unfold J F noise C extra
  omega

theorem copiesSplit (m n : Nat) : copies X (m+n)=copies X m++copies X n := by
  induction m with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih =>
    rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

theorem front (x y : Word) (i : Nat) (l : i≤5*y.length+4) :
    ∃ u v : Word, u.length=5*i+1 ∧ resultTape x y=u++flag x::v := by
  by_cases h : true∈x
  · have a : i+1≤5*A x y := by have := wide x y h;omega
    let z := 5*A x y-(i+1)
    refine ⟨copies X i++[false], [false,false,false]++copies X z++zeros (5*B x y),?_,?_⟩
    · rw [List.length_append,copies.length];rfl
    rw [resultTape,show 5*A x y=i+(z+1) by unfold z;omega,copiesSplit,
      copies,(trueFlag x).mpr h]
    simp [X,List.append_assoc]
  have a : 5*i+2≤5*B x y := by
    have u := (limits x y).1
    unfold extra at u
    omega
  refine ⟨zeros (5*i+1),zeros (5*B x y-(5*i+2)),by simp [zeros],?_⟩
  rw [resultTape,(empty _ _).mpr h,(falseFlag _).mpr h]
  change zeros (5*B x y)=zeros (5*i+1)++false::zeros (5*B x y-(5*i+2))
  unfold zeros
  rw [←List.replicate_succ,List.replicate_append_replicate,show 5*i+1+(5*B x y-(5*i+2)+1)=5*B x y by omega]

variable (a b r : Nat) (x y : Word)

theorem repeats (i : Nat) (l : i≤5*y.length+4) :
    ∃ v : Word, line source (input a b r x y)
      (V (span a b r x.length y.length) x y+(5*i+1))=flag x::v := by
  obtain ⟨u,v,p,e⟩ := front x y i l
  have h := sweep ((tapeAt a b r x y).trans e)
  rw [p,List.cons_append] at h
  exact ⟨_,h⟩

theorem steady (i : Nat) (l : i≤y.length+4) :
    ∃ v : Word, line source (input a b r x y)
      (J (span a b r x.length y.length) x.length y.length+5*i)=flag x::v := by
  rw [rank,Nat.add_assoc,show 5*skip y+1+5*i=5*(skip y+i)+1 by omega]
  exact repeats a b r x y _ (by unfold skip;omega)

theorem writes (i : Nat) (l : i≤y.length+4) :
    let j := J (span a b r x.length y.length) x.length y.length+5*i
    let w := input a b r x y
    ∃ v : Word, line source w j=flag x::v ∧
      line source w (j+1)=v++(if flag x then P else []) := by
  obtain ⟨v,e⟩ := steady a b r x y i l
  let j := J (span a b r x.length y.length) x.length y.length+5*i
  have d : table source j=P := by
    have g : j%5=0 := by unfold j J base span width;omega
    change [P,Y,X,[false],ForwardLoom.Bobbin.Z][j%5]! = _
    rw [g];rfl
  refine ⟨v,e,?_⟩
  dsimp only
  rw [tick,e,d]
  cases flag x <;> simp [takeOne]

end Rule30.Copper.GuardField
