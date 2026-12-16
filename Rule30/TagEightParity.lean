import Rule30.TagEightGrowth

namespace Rule30.TagEight

open Letter
open HiddenTile.Ivy.Fifo (line)

/-- n is positive here. The Boolean input sets the desired parity
of the number of divisions by two before the first odd quotient. -/
theorem valuation (k m : Nat) (b : Bool) :
    stops rules (input ((2^k)*(2*m+1)) b) ↔ k%2=if b then 0 else 1 := by
  induction k generalizing b with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,parity]
    cases b <;> decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,half,ih]
    cases b <;> simp <;> omega

theorem blank (b : Bool) : ¬stops rules (input 0 b) := by
  have v (k : Nat) : ∃c, play rules (input 0 b) k=input 0 c := by
    induction k with
    | zero => exact ⟨b,rfl⟩
    | succ k ih =>
      obtain ⟨c,h⟩ := ih
      rw [play,h]
      exact ⟨!c,by cases c <;> rfl⟩
  rintro ⟨k,h⟩
  obtain ⟨c,e⟩ := v k
  rw [e] at h
  cases c <;> contradiction

def width (i : Nat) := 2^(2*i)
def left (i : Nat) := encode (List.replicate (width i) A)
def right (i : Nat) := encode (input (width i) false)

theorem pair (i j : Nat) :
    left i++right j=encode (input (width i+width j) false) := by
  have u (n m : Nat) : List.replicate (n+m) A=List.replicate n A++List.replicate m A := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_add,List.replicate_succ,ih];rfl
  simp only [left,right,input,pad,encode,u,List.flatMap_append,List.append_assoc]

theorem same (i : Nat) : stops rules (input (width i+width i) false) := by
  have e : width i+width i=2^(2*i+1)*(2*0+1) := by
    rw [Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.pow_succ,Nat.mul_two]
    rfl
  rw [e,valuation]
  change _=1
  omega

theorem other (i j : Nat) (l : i<j) :
    ¬stops rules (input (width i+width j) false) := by
  let k := 2*j-(2*i+1)
  have e : width i+width j=2^(2*i)*(2*2^k+1) := by
    unfold width
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←Nat.pow_succ,←Nat.pow_add,
      show 2*i+1+k=2*j by unfold k;omega,Nat.add_comm]
  rw [e,valuation]
  change ¬_=1
  omega

theorem compare (i j : Nat) :
    Halts CTS.next CTS.halted (CTS.initial (program rules) (left i++right j)) ↔ i=j := by
  rw [pair,halts]
  rcases Nat.lt_trichotomy i j with h|rfl|h
  · exact iff_of_false (other _ _ h) (Nat.ne_of_lt h)
  · exact iff_of_true (same _) rfl
  rw [Nat.add_comm]
  exact iff_of_false (other _ _ h) (Nat.ne_of_gt h)

end Rule30.TagEight
