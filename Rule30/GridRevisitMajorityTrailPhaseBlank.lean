import Rule30.GridRevisitMajorityTrailPhaseRaw

/-!
A maximal initial run of zeros on the last phase ray forces a triangular blank region. It identifies phase zero without reading any inner site.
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

theorem reset (k : Nat) (t : Nat) : ∀j≤pin k,
    steps spike (t+2^(k+1)) j=steps spike t j := by
  intro j l
  rw [Nat.pow_succ,Nat.mul_two,←Nat.add_assoc]
  by_cases e : j<pin k
  · rw [cycle k _ _ e,cycle k _ _ e]
  rw [show j=pin k by omega,flip,flip,Bool.not_not]

theorem near (t : Nat) : steps spike t 1=steps spike t 2 ∧ steps spike t 0=true := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [steps,push,push,push,ih.1,ih.2]
    simp

theorem forces (a : steps x t (i+2)=false) (b : steps x (t+1) (i+2)=false) :
    steps x t i=false ∧ steps x t (i+1)=false := by
  rw [steps,push,a] at b
  cases p : steps x t i <;> cases q : steps x t (i+1) <;> simp_all

theorem wedge (h : ∀t,2*t<n → steps x t n=false) (u : 2≤i) (v : i≤n) :
    x i=false := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : i=n
    · subst i;exact h 0 (by omega)
    by_cases f : i+1=n
    · have a:=forces (i:=i-1) (t:=0) (x:=x)
        (by rw [show i-1+2=n by omega];exact h 0 (by omega))
        (by rw [show i-1+2=n by omega];exact h 1 (by omega))
      rw [show i-1+1=i by omega] at a
      exact a.2
    apply ih (n-2) (by omega) _ (by omega)
    intro t l
    exact (forces (x:=x) (i:=n-2) (t:=t)
      (by rw [show n-2+2=n by omega];exact h t (by omega))
      (by rw [show n-2+2=n by omega];exact h (t+1) (by omega))).1

theorem empty (h : ∀t,2*t<pin k → steps spike (r+t) (pin k)=false) (l : 0<k) :
    ∀i≤pin k,steps spike r i=spike i := by
  intro i u
  have e : ∀t,2*t<pin k → steps (steps spike r) t (pin k)=false := by
    intro t b;rw [←steps_add];exact h t b
  match i with
  | 0 => exact (near r).2
  | 1 => exact (near r).1.trans (wedge e (i:=2) (by decide) (lower _ l))
  | i+2 => simpa [spike] using wedge e (i:=i+2) (by omega) u

theorem unique_blank (l : 0<k) (a : 0<r) (b : r<2^(k+1))
    (h : ∀t,2*t<pin k → steps spike (r+t) (pin k)=false) : False := by
  obtain ⟨j,_,t⟩ := separates a b
  apply t
  rw [Nat.zero_add,steps_add]
  exact (Machine.Fixed.tickSame (n:=pin k+1) (fun i u=>empty h l i (by omega)) j _ (by omega)).symm

end Trail.Phase

end Rule30.Grid.Revisit.Majority
