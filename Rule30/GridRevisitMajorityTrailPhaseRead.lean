import Rule30.GridRevisitMajorityTrailPhaseCode

/-!
An antiperiod of length 2^k prevents every shorter period than 2^(k+1), even after discarding a prefix. One outer ray therefore distinguishes all equal-length phase words.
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
variable {u v : List Bool} {f : Nat → Bool} {r s k p d : Nat}

theorem multiple (h : ∀j, f j=f (j+d)) (n : Nat) (j : Nat) : f j=f (j+d*n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,←h,←ih]

theorem full (h : ∀j,f (j+2^k)= !f j) : ∀j,f j=f (j+2^(k+1)) := by
  intro j
  rw [Nat.pow_succ,Nat.mul_two,←Nat.add_assoc,h,h,Bool.not_not]

theorem no_shorter (h : ∀j,f (j+2^k)= !f j) (e : ∀j,f j=f (j+d))
    (a : 0<d) (b : d<2^(k+1)) : False := by
  induction k generalizing f d with
  | zero =>
    have z : d=1 := by simp at b;omega
    have w := e 0
    rw [z,←show (2:Nat)^0=1 from rfl,h] at w
    simp at w
  | succ k ih =>
    by_cases y : d%2=0
    · let g := fun j=>f (2*j)
      have t : ∀j,g (j+2^k)= !g j := by
        intro j
        simp only [g,Nat.mul_add,show 2*2^k=2^(k+1) by rw [Nat.pow_succ,Nat.mul_comm],h]
      have z : ∀j,g j=g (j+d/2) := by
        intro j
        simp only [g,Nat.mul_add,show 2*(d/2)=d by omega,e (2*j)]
      rw [Nat.pow_succ] at b
      exact ih t z (by omega) (by omega)
    let p := 2^(k+1)
    have q : d*p=p+2^(k+1+1)*(d/2) := by
      conv => lhs;rw [show d=1+2*(d/2) by omega,Nat.add_mul,Nat.one_mul]
      rw [Nat.mul_comm (2*(d/2)),←Nat.mul_assoc,Nat.pow_succ]
    have u := multiple e p 0
    rw [Nat.zero_add,q,←multiple (full h)] at u
    have v := h 0
    rw [Nat.zero_add] at v
    exact (by decide : ∀a b : Bool,a=b → b=(!a) → False) _ _ u v

theorem whole (h : ∀j,f j=f (j+p)) (e : ∀j<p,f j=f (j+d)) (a : 0<p) :
    ∀j,f j=f (j+d) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases l : j<p
    · exact e _ l
    have u := ih (j-p) (by omega)
    rw [h (j-p),h (j-p+d),show j-p+p=j by omega,show j-p+d+p=j+d by omega] at u
    exact u

theorem separates (a : r<s) (b : s<2^(k+1)) :
    ∃j, j<2^(k+1) ∧ steps spike (r+j) (pin k) ≠ steps spike (s+j) (pin k) := by
  let g := fun j=>steps spike (r+j) (pin k)
  have h : ∀j,g (j+2^k)= !g j := by
    intro j
    dsimp only [g]
    rw [←Nat.add_assoc,flip]
  apply Classical.byContradiction
  intro e
  apply no_shorter h (d:=s-r) _ (by omega) (by omega)
  apply whole (full h) _ (by omega)
  intro j l
  dsimp only [g]
  rw [show r+(j+(s-r))=s+j by omega]
  exact Classical.byContradiction (fun ne=>e ⟨j,l,ne⟩)

theorem observe (a : u.length=k+1) (b : v.length=k+1) (d : u≠v) :
    ∃j,j<2^(k+1) ∧ steps (tape u) j (pin k) ≠ steps (tape v) j (pin k) := by
  have t := small u
  have w := small v
  rw [a] at t
  rw [b] at w
  have e : time u≠time v := fun h=>d (unique_time (a.trans b.symm) h)
  unfold tape
  simp only [←steps_add]
  by_cases z : time u<time v
  · exact separates z w
  obtain ⟨j,l,n⟩ := separates (by omega : time v<time u) t
  exact ⟨j,l,Ne.symm n⟩

end Trail.Phase

end Rule30.Grid.Revisit.Majority
