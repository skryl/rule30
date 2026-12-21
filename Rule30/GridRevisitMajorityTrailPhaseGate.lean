import Rule30.GridRevisitMajorityTrailPhaseDrive

/-!
The OR of the two outermost live rays has full temporal period, even when it is not complemented after half a period. A fresh raw cell updates by that OR.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail.Phase
variable {x y : Tape} {u v : List Bool} {k p r s i n t : Nat}

theorem positive (k : Nat) : 0<pin k := by
  induction k with
  | zero => rw [origin];decide
  | succ k ih => exact Nat.lt_trans ih (inc k)

theorem lower (k : Nat) (e : 0<k) : 2≤pin k := by
  cases k with
  | zero => omega
  | succ k => have a := positive k;have b := inc k; omega

def pulse (k t : Nat) := steps spike t (pin k) || steps spike t (pin k-1)

theorem change (k : Nat) (h : 0<k) : pulse k 0≠pulse k (0+2^k) := by
  have z : steps spike 0 (pin k-1)=false := by
    have a := lower k h
    simp [steps,spike,show pin k-1≠0 by omega]
  have a := positive k
  rw [pulse,pulse,flip,cycle k _ _ (by omega),z]
  simp

theorem again (k t : Nat) : pulse k t=pulse k (t+2^(k+1)) := by
  have a := positive k
  rw [pulse,pulse,Nat.pow_succ,Nat.mul_two,←Nat.add_assoc,
    flip,flip,cycle k _ _ (by omega),cycle k _ _ (by omega),Bool.not_not]

theorem residue {d : Nat} (a : 0<d) (b : d<2^(k+1)) :
    ∃u v:Nat,d*u=2^k+2^(k+1)*v := by
  induction k generalizing d with
  | zero =>
    refine ⟨1,0,?_⟩
    simp at b ⊢
    omega
  | succ k ih =>
    by_cases e : d%2=0
    · rw [Nat.pow_succ] at b
      obtain ⟨u,v,p⟩ := ih (d:=d/2) (by omega) (by omega)
      refine ⟨u,v,?_⟩
      rw [show d=2*(d/2) by omega,Nat.mul_assoc,p,Nat.mul_add,
        ←Nat.mul_assoc,show 2*2^(k+1)=2^(k+1+1) by rw [Nat.pow_succ 2 (k+1),Nat.mul_comm],
        show 2*2^k=2^(k+1) by rw [Nat.pow_succ,Nat.mul_comm]]
    refine ⟨2^(k+1),d/2,?_⟩
    conv => lhs; rw [show d=1+2*(d/2) by omega,Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_comm (2*(d/2)),←Nat.mul_assoc,Nat.pow_succ 2 (k+1)]

theorem unique_pulse (k : Nat) (l : 0<k) (a : r<s) (b : s<2^(k+1)) :
    ∃j,j<2^(k+1) ∧ pulse k (r+j)≠pulse k (s+j) := by
  apply Classical.byContradiction
  intro e
  have g : ∀j, pulse k (r+j)=pulse k (r+(j+(s-r))) := by
    refine whole (f:=fun j=>pulse k (r+j)) (p:=2^(k+1)) ?_ ?_ (by omega)
    · intro j;dsimp only;rw [←Nat.add_assoc,again k (r+j)]
    intro j y;dsimp only
    rw [show r+(j+(s-r))=s+j by omega]
    exact Classical.byContradiction (fun n=>e ⟨j,y,n⟩)
  obtain ⟨u,v,w⟩ := residue (k:=k) (d:=s-r) (by omega) (by omega)
  have f := multiple (f:=fun j=>pulse k (r+j)) (d:=s-r) g u (2^(k+1)-r)
  rw [w,←Nat.add_assoc r,show r+(2^(k+1)-r)=2^(k+1) by omega] at f
  apply change _ l
  rw [again k 0,again k (0+2^k),Nat.zero_add,Nat.zero_add,
    Nat.add_comm (2^k) (2^(k+1))]
  rw [←Nat.add_assoc,←multiple (again k)] at f
  exact f

end Trail.Phase

end Rule30.Grid.Revisit.Majority
