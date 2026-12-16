import Rule30.ForwardLoomBobbinRotor

/-! The short rotor's two ordinary X records are genuine operands.
Both records are regenerated each round. A switched record changes
which high command is executed, hence which five-symbol record it writes. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Rotor
open HiddenTile.Ivy.Fifo (Word line tick table takeOne)
open Logic (bit)


def input (x y : Bool) :=
  body.take 105++bit x++(body.drop 110).take 5++bit y++body.drop 120

def daughter (x y : Bool) :=
  body.take 57++bit (!x)++(body.drop 62).take 5++bit (!y)++body.drop 72

def address (b : Bool) : Digit := if b then 2 else 1
def payload (x y : Bool) : Tape :=
  [3,4,2,4,2,0,1,4,0,1,3,1,2,address x,0,address y,0]

theorem regular : input false false=seed 0 ∧ daughter false false=seed 0 := by
  decide +kernel

theorem layout (x y : Bool) :
    (input x y).length=125 ∧ (daughter x y).length=125 ∧
    scan 0 (input x y)=⟨0,front++payload x y⟩ ∧
    children (payload x y++back)=daughter x y := by
  cases x <;> cases y <;> decide +kernel

theorem regenerate (x y : Bool) :
    line source (input x y) 170=daughter x y := by
  have a := layout x y
  have e := produced (input x y) 0
  have v : line source (input x y) 125=link++children (payload x y) := by
    change line source (input x y) (0+(input x y).length)=children (scan 0 (input x y)).ones at e
    rw [Nat.zero_add,a.1,a.2.2.1] at e
    exact e.trans List.flatMap_append
  have f := sweep (x:=link) v
  rw [parts.2.1,show phase 125=0 by rfl,parts.2.2.2.1] at f
  rw [←a.2.2.2,children,List.flatMap_append]
  exact f

def pulse (w : Word) (t : Nat) (b : Bool) :=
  ∃ys,line source w t=true::ys ∧ line source w (t+1)=ys++bit (!b)

theorem writes {w : Word} {t : Nat} {b : Bool} (h : w[t]?.getD false=true)
    (a : phase t=address b) : pulse w t b := by
  have l : t<w.length := by
    apply Decidable.byContradiction
    intro bad
    rw [List.getElem?_eq_none (by omega)] at h
    contradiction
  have e := (offset w w [] 0 t (List.append_nil w).symm l).2.trans h
  rw [Nat.zero_add] at e
  unfold pulse
  cases v : line source w t with
  | nil => rw [v] at e;contradiction
  | cons u us =>
    rw [v] at e
    change u=true at e
    subst u
    refine ⟨us,rfl,?_⟩
    have g : table source t=bit (!b) := by
      change birth (phase t)=_
      rw [a]
      cases b <;> rfl
    rw [tick,v,g]
    rfl

theorem bothWrites (x y : Bool) :
    pulse (input x y) (105+(address x).val) x ∧ pulse (input x y) (115+(address y).val) y := by
  constructor <;> apply writes <;> cases x <;> cases y <;> decide +kernel

theorem renewal (k : Nat) :
    line source (seed 0) (170*k)=input false false ∧
    pulse (seed 0) (170*k+106) false ∧ pulse (seed 0) (170*k+116) false ∧
    line source (seed 0) (170*k+170)=daughter false false := by
  have a (t : Nat) : pulse (seed 0) (170*k+t) false ↔ pulse (seed 0) t false := by
    unfold pulse
    rw [(periodic 0 k t).2,Nat.add_assoc,(periodic 0 k (t+1)).2]
  rw [a,a,regular.2,(periodic 0 k 170).2,returns,repeatAt]
  have e := bothWrites false false
  rw [regular.1] at e
  exact ⟨regular.1.symm,e.1,e.2,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Rotor
