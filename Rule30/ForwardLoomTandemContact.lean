import Rule30.ForwardLoomTandemFirst

/-! Both choices are adjacent in the physical row. An actual
Rule 30 update takes their conjunction at site 1. -/
namespace Rule30.ForwardLoom.Tandem
open Seam Watched.Control
open Recall (Travel)

theorem firstReceipt (s : Trial) (w : Word) :
    let X := rowA s w
    let Y := receipt s w
    X 0=true ∧ X 1=true ∧ X 2=s.older ∧ X 3=false ∧ X 4=false ∧
      returned Y=[false,false,!s.older,s.older] := by
  have a (j : Nat) (l : j<4) : rowA s w (1+↑j)=(1+2*s.older.toNat : Nat).testBit j := by
    rw [rowA,right,Watched.initial _ 4 j l,show 2^4=16 from rfl,(parked s).1]
  have r : run (rowA s w) 1=receipt s w := (give s w).eq
  have e : receipt s w 0=false := rfl
  have b : rowA s w 0=true := rfl
  have z : rowA s w 1=true ∧ rowA s w 2=s.older ∧ rowA s w 3=false ∧ rowA s w 4=false := by
    refine ⟨?_,?_,?_,?_⟩
    · exact (a 0 (by decide)).trans (by cases s.older <;> rfl)
    · exact (a 1 (by decide)).trans (by cases s.older <;> rfl)
    · exact (a 2 (by decide)).trans (by cases s.older <;> rfl)
    exact (a 3 (by decide)).trans (by cases s.older <;> rfl)
  obtain ⟨f,g,h,i⟩ := z
  refine ⟨b,f,g,h,i,?_⟩
  rw [returned,e,←r,run,run]
  change [false,localRule (rowA s w 0) (rowA s w 1) (rowA s w 2),
    localRule (rowA s w 1) (rowA s w 2) (rowA s w 3),
    localRule (rowA s w 2) (rowA s w 3) (rowA s w 4)]=_
  rw [b,f,g,h,i];cases s.older <;> rfl

theorem contactBits (s : Trial) (w : Word) :
    let X := rowB s w
    let Y := result s w
    X 0=true ∧ X 1=(!s.b) ∧ X 2=(!s.c) ∧ Y 0=false ∧
      Y 1=(s.b && s.c) ∧ run Y 1 0=(!(s.b && s.c)) := by
  have g (j : Nat) (l : j<2) :
      rowB s w (1+↑j)=((!s.b).toNat+2*(!s.c).toNat).testBit j := by
    rw [rowB,right,Watched.initial _ 2 j l,show 2^2=4 from rfl,(backAgain s).2.2.1]
  have a : rowB s w 0=true := rfl
  have b : rowB s w 1=(!s.b) := (g 0 (by decide)).trans (by cases s.b <;> cases s.c <;> rfl)
  have c : rowB s w 2=(!s.c) := (g 1 (by decide)).trans (by cases s.b <;> cases s.c <;> rfl)
  have k : result s w 0=false := rfl
  have h : result s w 1=(s.b && s.c) := by
    rw [←(respond s w).eq]
    change localRule (rowB s w 0) (rowB s w 1) (rowB s w 2)=_
    rw [a,b,c];cases s.b <;> cases s.c <;> rfl
  refine ⟨a,b,c,k,h,?_⟩
  change localRule true (result s w 0) (result s w 1)=_
  rw [k,h];cases s.b <;> cases s.c <;> rfl

end Rule30.ForwardLoom.Tandem
