import Rule30.ComplexityPermuteNetwork
import Rule30.ComplexityPermuteSize

/-! Exact physical length for any network of optional switches.
Each level uses the lesser of the whole width and the number of
potential predecessors of two labels. -/
namespace Rule30.Complexity.Uniform.Route.Permute.Link
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 4000000
set_option Elab.async false
variable {α : Type} {n d : Nat}

theorem padSize (j : Nat) : (pad (α:=α) j).length=13*j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pad,List.length_append,neutral,thirteen,ih,Nat.mul_succ,Nat.add_comm]

theorem width (l : Left α n) (r : Right α n) (prev : End n) (ys : List (Fin n))
    (a : ∀p q,(l p q).length=d) (b : ∀x,(r x).length=d) :
    (body l r prev ys).length=ys.length*(d+d)+d := by
  induction ys generalizing prev with
  | nil => simp [body,a]
  | cons y ys ih =>
    rw [body,List.length_append,List.length_append,a,b,ih,List.length_cons,Nat.succ_mul]
    omega

theorem positive (n d : Nat) : 0<count n d := by
  cases d <;> simp [count,units]

theorem balance (n d k : Nat) (h : k≤limit n d) :
    k*(count n d+count n d)+count n d+13+13*slack n d k=count n (d+1) := by
  have e : 13*slack n d k=(limit n d-k)*(count n d+count n d) := by
    unfold slack count
    rw [show 2*(limit n d-k)=(limit n d-k)+(limit n d-k) by omega]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
  have r : count n (d+1)=limit n d*(count n d+count n d)+count n d+13 := by
    unfold count
    rw [units,show 2*limit n d=limit n d+limit n d by omega]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_comm,Nat.mul_assoc,
      Nat.mul_left_comm]
  rw [e,r,Nat.sub_mul]
  have l := Nat.mul_le_mul_right (count n d+count n d) h
  omega

variable (a : Network α n)

theorem length (d t : Nat) (x : Fin n) (m : Mode) (h : Hue) (p q : End n) :
    (program a d t x m h p q).length=count n d := by
  induction d generalizing t x m h p q with
  | zero => rw [program,leaf,thirteen];rfl
  | succ d ih =>
    rw [program,List.length_append,padSize,shortBody,List.length_append,correction,thirteen,
      width _ _ _ _ (fun u w => ih _ _ _ _ u w) (fun y => ih _ y _ _ _ _)]
    exact balance _ _ _ (bounded ..).2

theorem lengthScript (d t : Nat) (x z : Fin n) :
    (script a d t x z).length=count n d+1 := by
  rw [script,query,List.length_append,length];rfl

def time (n d : Nat) := clock (count n d+1)

theorem ticks (n d : Nat) : time n d=6792+88140*units n d := by
  unfold time count clock
  omega

theorem smaller (n d : Nat) : units n d≤Permute.units n d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [units,Permute.units]
    exact Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ
      (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))) ih)

end Rule30.Complexity.Uniform.Route.Permute.Link
