import Rule30.CompassTurnEncoding

/-!
The compilation phase uses the sum of the powers of two dividing
successive integers. An ordinary step of the rank now costs a function
of the physical stopping address alone.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime
open Gray (index selected boundary)
open Tally (point indexed)

def total : Nat → Nat
  | 0 => 0
  | n+1 => total n+2^(index n)

def phase (n : Nat) := n+1+32*total n

theorem low (m : Nat) : index (2*m)=0 := selected (m:=m) (by simp)

theorem high (m : Nat) : index (2*m+1)=index m+1 := by
  obtain ⟨u,h⟩ := boundary m
  apply selected (m:=u)
  rw [Nat.pow_succ',Nat.mul_assoc,←h]
  omega

theorem even (m : Nat) : total (2*m)=m+2*total m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,total,total,high,low,ih,total,Nat.pow_succ]
    omega

theorem odd (m : Nat) : total (2*m+1)=m+1+2*total m := by
  rw [total,low,even];omega

theorem level (j m : Nat) :
    2*total (point j m)=2^j*(j*(m+1)+2*total m) := by
  induction j with
  | zero => simp [point]
  | succ j ih =>
    have e : point (j+1) m=2*point j m+1 := by
      have u := indexed (j+1) m
      rw [Nat.pow_succ',Nat.mul_assoc,←indexed] at u
      omega
    rw [e,odd,Nat.pow_succ',Nat.succ_mul j (m+1),Nat.mul_assoc 2 (2^j),
      show j*(m+1)+(m+1)+2*total m=(m+1)+(j*(m+1)+2*total m) by omega,
      Nat.mul_add (2^j),←ih,←indexed]

theorem block (j m : Nat) :
    phase (point j m)=2^j*((m+1)+16*(j*(m+1)+2*total m)) := by
  rw [phase,indexed,show 32*total (point j m)=16*(2*total (point j m)) by omega,
    level,Nat.mul_add (2^j) (m+1),Nat.mul_left_comm 16]

theorem residue {n j : Nat} (h : j=index n) :
    ∃ k, phase n=n+1+2^(j+4)*k := by
  let u := 2*(n/2^(j+1))
  have e : n=point j u := by rw [point,←Turn.starts h,Nat.add_sub_cancel]
  refine ⟨j*(u+1)+2*total u,?_⟩
  rw [e,block,indexed,Nat.mul_add,←Nat.mul_assoc,Nat.pow_add]

theorem rising (n : Nat) : phase n<phase (n+1) := by have := Nat.two_pow_pos (index n);rw [phase,phase,total];omega

theorem monotone {a b : Nat} (h : a≤b) : phase a+(b-a)≤phase b := by
  induction b with
  | zero => rw [show a=0 by omega];simp
  | succ b ih =>
    by_cases v : a=b+1
    · rw [v];simp
    have := rising b
    have u := ih (by omega)
    omega

end Rule30.Rotor.Front.Pair.Compass.Chime
