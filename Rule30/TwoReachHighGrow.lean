import Rule30.TwoReachHighProgram
import Rule30.TwoReachPairGrow

/-!
The alternating grow-and-reload machine exposes each retained
threshold crossing on its own raw site. For every fixed positive
threshold, each of these two high flags separately has no eventual
period in the pair clock.
-/
namespace Rule30.Two.Reach.High.Grow
open Rule30.Two.Reach.Pair.Grow (table start side phase clock output)

def x (t n : Nat) := sample t table start n 7
def y (t n : Nat) := sample t table start n 4

theorem visible (t j : Nat) {k : Nat} (h : k≤j) :
    x t (clock j+k)=flag t (phase (side j) j k).x ∧
    y t (clock j+k)=flag t (phase (side j) j k).y := by
  have a := physical t table start (clock j+k)
  rw [output j h] at a
  exact a

theorem first_late (t n d : Nat) (h : 0<t) (v : 0<d) :
    ∃ i, n≤i ∧ x t i=true ∧ x t (i+d)=false := by
  let j := 2*(n+t+d)
  let k := j+1-t-d
  have a : n≤k := by unfold k j;omega
  have b : k+d≤j := by unfold k j;omega
  have u : side j=false := decide_eq_false (by unfold j;omega)
  refine ⟨clock j+k,by omega,?_⟩
  rw [Nat.add_assoc,(visible t j (show k≤j by omega)).1,(visible t j b).1,u]
  simp only [phase,Bool.false_eq_true,if_false,flag,decide_eq_true_eq,decide_eq_false_iff_not]
  unfold k j
  omega

theorem second_late (t n d : Nat) (h : 0<t) (v : 0<d) :
    ∃ i, n≤i ∧ y t i=true ∧ y t (i+d)=false := by
  let j := 2*(n+t+d)+1
  let k := j+1-t-d
  have a : n≤k := by unfold k j;omega
  have b : k+d≤j := by unfold k j;omega
  have u : side j=true := decide_eq_true (by unfold j;omega)
  refine ⟨clock j+k,by omega,?_⟩
  rw [Nat.add_assoc,(visible t j (show k≤j by omega)).2,(visible t j b).2,u]
  simp only [phase,if_true,flag,decide_eq_true_eq,decide_eq_false_iff_not]
  unfold k j
  omega

end Rule30.Two.Reach.High.Grow
