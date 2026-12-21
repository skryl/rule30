import Rule30.RayPeriod
import Rule30.Cascade

/-!
Two endpoints with a blank interior meet in one XOR at the exact light cone. Earlier cells recover on a common dyadic schedule.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Sparse
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y : Row} {j i : Int} {n d k p t : Nat}

theorem next (x : Row) (t : Nat) (j : Int) :
    frame x (t+1) j = (frame x t j ^^ (frame x t (j+1) || frame x t (j+2))) := by
  unfold frame
  rw [run,step,localRule,
    show j+↑(t+1:Nat)-1=j+↑t by omega,
    show j+↑(t+1:Nat)+1=j+2+↑t by omega,show j+↑(t+1:Nat)=j+1+↑t by omega]

theorem agree (h : ∀i,j≤i → i≤j+2*t → x i=y i) : frame x t j=frame y t j :=
  light_cone (fun i l r=>h i (by omega) (by omega))

theorem hold (h : ∀i,j<i → i≤j+2*t → x i=false) : frame x t j=x j := by
  induction t generalizing j with
  | zero => rw [Ruler.origin]
  | succ t ih =>
    rw [next,ih (j:=j) (fun i a b=>h i a (by omega)),
      ih (j:=j+1) (fun i a b=>h i (by omega) (by omega)),
      ih (j:=j+2) (fun i a b=>h i (by omega) (by omega)),
      h (j+1) (by omega) (by omega),h (j+2) (by omega) (by omega)]
    simp

theorem meet (l : 0<t) (h : ∀i,j<i → i<j+2*t → x i=false) :
    frame x t j=(x j ^^ x (j+2*t)) := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    rw [next,hold (j:=j) (fun i a b=>h i a (by omega)),
      hold (j:=j+1) (fun i a b=>h i (by omega) (by omega)),
      h (j+1) (by omega) (by omega),Bool.false_or]
    by_cases a : t=0
    · subst t;rw [Ruler.origin];rfl
    rw [ih (j:=j+2) (by omega) (fun i a b=>h i (by omega) (by omega)),
      h (j+2) (by omega) (by omega),
      show j+2+2*t=j+2*↑(t+1:Nat) by omega]
    simp

def Returns (d t : Nat) := 0<t ∧
  ∀x : Row,(∀i : Int,2*d<i → x i=false) → ∀i : Int,0≤i → i<2*d → frame x t i=x i

theorem common (d : Nat) : Returns d (2^(2*d)) := by
  refine ⟨Nat.two_pow_pos _,?_⟩
  intro x b i l r
  let j : Int := 2*d-1
  have tail : ∀k : Int,k<0 → Cascade.frame x j (0+1) k=Cascade.frame x j 0 k := by
    intro k a
    rw [Cascade.update,Cascade.frame,Cascade.frame,Cascade.frame,run,
      b (j+↑(0:Nat)-(k-1)) (by unfold j;omega),
      b (j+↑(0:Nat)-(k-2)) (by unfold j;omega)]
    simp
  have a := Cascade.repeat_from_tail _ _ _ _ tail (2*d) 0 (j-i) (by unfold j;omega)
  simpa [Cascade.frame,frame,show j-(j-i)=i by omega,show j+↑(2^(2*d):Nat)-(j-i)=i+↑(2^(2*d):Nat) by omega,run] using a

theorem reload (g : Returns d t) (h : ∀j : Int,2*d<j → j<2*(d+t:Nat) → x j=false)
    (l : 0≤i) (r : i<2*d) : frame x t i=x i := by
  let y : Row := fun j => if j≤2*d then x j else false
  have e : frame x t i=frame y t i := by
    apply agree
    intro j a b
    unfold y;split
    · rfl
    exact h _ (by omega) (by omega)
  rw [e,g.2 y (by intro j u;exact if_neg (by omega)) i l r]
  exact if_pos (by omega)

end Rule30.Grid.Revisit.Majority.Trail.Sparse
