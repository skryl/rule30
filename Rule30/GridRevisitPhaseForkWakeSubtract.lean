import Rule30.GridRevisitPhaseForkWakeTableLogic

/-!
A conditional two-bit decrement on six neighboring cells with open
exteriors. Bits Z and Q are read and updated on their own moving rays.
The units digit is written after one tick, the twos digit after two.
At the latter time the units digit is present in complemented form.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract
open HiddenTile
open Ruler (frame)
open Relay (put)

def Gate (x : Row) (j : Int) (z q g : Bool) :=
  x j=z ∧ x (j+2)=q ∧ x (j+3)=g ∧ x (j+4)=false ∧ x (j+5)=true ∧
  (g=true → x (j+1)=false)
def lo (q g : Bool) := q ^^ g
def hi (z q g : Bool) := z ^^ (!q && g)
def value (z q : Bool) := 2*z.toNat+q.toNat
def Written (x : Row) (j : Int) (z q g : Bool) :=
  frame x 1 (j+2)=lo q g ∧ frame x 2 j=hi z q g ∧ frame x 2 (j+2)=(!lo q g)
def replace (x : Row) (j : Int) (z q : Bool) :=
  put (put x j z) (j+2) q

variable {x : Row} {j : Int} {z q g : Bool}

theorem bit (x : Row) (i : Int) :
    frame x 1 i=(x i ^^ (x (i+1) || x (i+2))) := by
  rw [show 1=0+1 from rfl,advance,Ruler.origin]
  rfl

theorem Gate.step (h : Gate x j z q g) : Written x j z q g := by
  have low : frame x 1 (j+2)=lo q g := by
    rw [bit,h.2.1,show j+2+1=j+3 by omega,h.2.2.1,show j+2+2=j+4 by omega,h.2.2.2.1]
    simp [lo]
  refine ⟨low,?_,?_⟩
  · rw [show 2=1+1 from rfl,Ruler.add,bit,low,
      bit x j,bit x (j+1),show j+1+1=j+2 by omega,show j+1+2=j+3 by omega,
      h.1,h.2.1,h.2.2.1]
    have v := h.2.2.2.2.2
    cases g
    · cases z <;> cases q <;> cases x (j+1) <;> decide
    rw [v rfl]
    cases z <;> cases q <;> decide
  rw [show 2=1+1 from rfl,Ruler.add,bit,low,show j+2+1=j+3 by omega,
    bit x (j+3),show j+3+2=j+5 by omega,h.2.2.2.2.1,show j+2+2=j+4 by omega,
    bit x (j+4),show j+4+1=j+5 by omega,h.2.2.2.2.1,h.2.2.2.1]
  simp

theorem Gate.update (h : Gate x j z q g) :
    value (frame x 2 j) (frame x 1 (j+2))=(value z q+4-g.toNat)%4 := by
  rw [h.step.2.1,h.step.1]
  cases z <;> cases q <;> cases g <;> decide

theorem Gate.replace (h : Gate x j z q g) (a b : Bool) :
    Gate (Subtract.replace x j a b) j a b g := by
  unfold Subtract.replace Gate
  simp only [put,if_true,if_neg (by omega : j≠j+2),if_neg (by omega : j+1≠j),
    if_neg (by omega : j+1≠j+2),if_neg (by omega : j+3≠j+2),if_neg (by omega : j+3≠j),
    if_neg (by omega : j+4≠j+2),if_neg (by omega : j+4≠j),if_neg (by omega : j+5≠j+2),
    if_neg (by omega : j+5≠j),h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,true_and]
  exact h.2.2.2.2.2

theorem Gate.off (h : Gate x j z q g) : Written (put x (j+3) false) j z q false := by
  apply Gate.step
  unfold Gate
  simp only [put,if_true,if_neg (by omega : j≠j+3),if_neg (by omega : j+2≠j+3),
    if_neg (by omega : j+4≠j+3),if_neg (by omega : j+5≠j+3),h.1,h.2.1,h.2.2.2.1,
    h.2.2.2.2.1,Bool.false_eq_true,false_implies,true_and]

theorem Gate.borrow (h : Gate x j z false true) :
    frame x 2 j=(!z) ∧ frame (put x (j+3) false) 2 j=z ∧
    frame (put x (j+2) true) 2 j=z := by
  have v : Subtract.replace x j z true=put x (j+2) true := by
    have e : put x j z=x := by
      funext i
      rw [put]
      split
      · subst i;exact h.1.symm
      rfl
    rw [Subtract.replace,e]
  rw [h.step.2.1,h.off.2.1,←v,(h.replace z true).step.2.1]
  simp [hi]

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract
