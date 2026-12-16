import Rule30.PentaLeverThirds
import Rule30.PentaSlantAlarm

/-! Eight leading commands control one generated digit. Every other
digit of the first generated row, and even its length, stays fixed. -/
namespace Rule30.Penta.Slant.Lever
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def control (a : Bool) : Word := [false,a,!a,!a,false,a,false,a]
def startWord (a : Bool) (l r : Word) := control a ++ input l r
def batch (a : Bool) : Word := [!a,false,false]

theorem size (a : Bool) (l r : Word) :
    (startWord a l r).length=8+4*(l.length+r.length) := by
  rw [startWord,List.length_append,Slant.size];rfl

theorem listPhases (a : Bool) (l r : Word) :
    highs 0 (startWord a l r)=
      highs 0 (control a) ++ runs false (2*l.count true) (2*r.count true) := by
  rw [startWord,concat,show (control a).length=8 by rfl,input,concat,width,
    start _ _ _ rfl,start _ _ _ (by omega),runs,
    show opposite false (2*l.count true)=true by simp [opposite,phase]]

theorem firstBatch (a : Bool) (l r : Word) :
    tape (startWord a l r) (8+4*(l.length+r.length))=
      batch a ++ (words false l ++ words true r) := by
  have e := block (startWord a l r) 0 (startWord a l r) [] (List.append_nil _).symm
  rw [Nat.zero_add,size,List.nil_append,listPhases,produced,List.flatMap_append,
    runs,List.flatMap_append,
    show opposite false (2*l.count true)=true by simp [opposite,phase]] at e
  cases a <;> exact e

theorem openSource (l r : Word) :
    drains (startWord false l r) ↔
      l.count true+1<r.count true ∨ 2*r.count true≤l.count true+1 := by
  have e : Seen (startWord false l r) false (2*l.count true+2) (2*r.count true) := by
    refine ⟨0,?_⟩
    change phase (0+(startWord false l r).length)=_ ∧ highs 0 (startWord false l r)=_
    rw [size,listPhases,runs,runs,
      show opposite false (2*l.count true+2)=opposite false (2*l.count true) by
        simp [opposite,phase]]
    exact ⟨by simp [phase];omega,rfl⟩
  rw [criterion e]
  simp [band];omega

theorem shifted (l r : Word) :
    Odd (startWord true l r) true (l.count true) (r.count true) := by
  have e : Present (startWord true l r) 0 false
      ([true,true,true] ++ runs false (2*l.count true) (2*r.count true)) := by
    change phase (0+(startWord true l r).length)=_ ∧ highs 0 (startWord true l r)=_
    rw [size,listPhases]
    exact ⟨by simp [phase];omega,rfl⟩
  have g := turned false (2*l.count true) (2*r.count true)
  rw [show (!phase (2*l.count true+2*r.count true))=true by simp [phase],
    show reverseFirst false (2*l.count true) (2*r.count true)=true by
      simp [reverseFirst,phase],
    show left false (2*l.count true)=l.count true by simp [left,kept];omega,
    show right false (2*l.count true) (2*r.count true)=r.count true by
      simp [right,kept,opposite,phase,show 2*l.count true%2≠1 by omega]] at g
  have c : Flow false [true,true,true] true [] :=
    (Flow.high false).join ((Flow.high true).join (Flow.high false))
  exact ⟨_,e.next (c.join g)⟩

theorem closedSource (l r : Word) :
    drains (startWord true l r) ↔ r.count true%3≠(l.count true+1)%3 := by
  rw [thirds _ _ _ _ (shifted l r)];rfl

def triple (u : Word) := u++u++u
def lhs (u : Word) := [true,true] ++ triple (u++List.replicate u.length true)
def rhs (u v : Word) := triple (pad u.length v)
def program (a : Bool) (u v : Word) := startWord a (lhs u) (rhs u v)

theorem counts (u v : Word) :
    (lhs u).count true+1=3*(u.count true+u.length+1) ∧
      (rhs u v).count true=3*(v.count true+u.length+1) := by
  simp [lhs,rhs,triple,List.count_append,score];omega

theorem verdict (a : Bool) (u v : Word) :
    drains (program a u v) ↔ a=false ∧ u.count true<v.count true := by
  have p := counts u v
  have g := short u
  unfold program
  cases a
  · rw [openSource];simp;omega
  rw [closedSource];simp;omega

end Rule30.Penta.Slant.Lever
