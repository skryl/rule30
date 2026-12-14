import Rule30.QuickPaceRun

/-!
Choose a word of any finite length starting with the two NAND inputs.
The same fixed detector checks the word on every instruction. The
automatic extra pass on zero causes no false report.
-/
namespace Rule30.Quick.Pace

def marker (w : List Bool) : Detector :=
  ⟨-6,clocked.pattern++[false]++w,by simp [clocked]⟩

def matchesAt (w : List Bool) (x : Nat) : Prop :=
  ∀ i : Fin w.length, (sweep x 1).testBit (2+i.val)=w.get i

theorem prior (w : List Bool) (u : Row) :
    (marker w).fires u ↔ clocked.fires u ∧ u 2=false ∧
      ∀ i : Fin w.length, u (3+↑i.val)=w.get i := by
  constructor
  · intro f
    refine ⟨?_,f ⟨8,by simp [marker,clocked]⟩,?_⟩
    · intro i
      have g := f ⟨i.val,by simp [marker];have := i.isLt;omega⟩
      simp only [marker,List.get_eq_getElem] at g ⊢
      rw [List.getElem_append_left (by simp;have := i.isLt;omega),List.getElem_append_left i.isLt] at g
      exact g
    intro i
    have l : i.val<w.length := i.isLt
    have g := f ⟨9+i.val,by simp [marker,clocked];omega⟩
    simp only [marker,clocked,List.get_eq_getElem,List.getElem_append_right,
      List.length_cons,List.length_nil] at g ⊢
    rw [List.getElem_append_right (by simp)] at g
    simpa [show (-6:Int)+(9+↑i.val)=3+↑i.val by omega,show 9+i.val-9=i.val by omega] using g
  rintro ⟨f,p,q⟩ ⟨j,l⟩
  simp only [marker,clocked,List.length_append,List.length_cons,List.length_nil] at l
  by_cases small : j<9
  · by_cases h : j=8
    · subst j;exact p
    have e := f ⟨j,by simp [clocked];omega⟩
    simp only [marker,List.get_eq_getElem]
    rw [List.getElem_append_left (by simp [clocked];omega),
      List.getElem_append_left (by simp [clocked];omega)]
    exact e
  simp only [marker,List.get_eq_getElem]
  rw [List.getElem_append_right (by simp [clocked];omega)]
  have e := q ⟨j-9,by omega⟩
  rw [show (-6:Int)+↑j=3+↑(j-9:Nat) by omega]
  exact e

variable {x : Nat}

theorem here (a : Active x) (w : List Bool) :
    (marker w).fires (input x) ↔ matchesAt w x := by
  unfold input
  rw [prior,and_iff_right (read a).1,and_iff_right (read a).2.1]
  rw [a.1.partial 1 (by decide)]
  unfold matchesAt
  apply forall_congr'
  intro i
  rw [show (3:Int)+↑i.val=1+↑(2+i.val:Nat) by omega,right]

def machine (w : List Bool) : Simulation advance (matchesAt w) (marker w) where
  Rel x y := Active x ∧ y=row x
  finish := by
    rintro x _ ⟨a,rfl⟩ m
    exact ⟨1,(here a w).mpr m⟩
  advance := by
    rintro x _ ⟨a,rfl⟩ m
    refine ⟨gap (result x),by have := positive (result x);omega,
      ⟨(reset a).1,step a⟩,?_⟩
    intro j l f
    have e := (interval a j l).mp ((prior _ _).mp f).1
    rw [e] at f
    exact m ((here a w).mp f)

theorem correct (w data : List Bool) :
    (marker w).eventually (code.row data) ↔ Halts advance (matchesAt w) (load data) := by
  rw [encoded]
  exact ((machine w).correct (show (machine w).Rel (load data) (row (load data)) from
    ⟨active data,rfl⟩)).symm

end Rule30.Quick.Pace
