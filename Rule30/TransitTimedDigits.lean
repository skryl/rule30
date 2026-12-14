import Rule30.TransitTimedWindow

/-!
The quotient remaining after dropping i binary digits identifies the
end. The observer uses no such quotient. These lemmas characterize
the residue tests made by its physical samples.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Timed
open Tally (point indexed quotient)
open Pulse (Word)

theorem discard (i j n : Nat) :
    point (i+j) n / 2^i=point j n := by
  have h := indexed (i+j) n
  rw [Nat.pow_add,Nat.mul_assoc,←indexed,Nat.mul_succ] at h
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]
    have := Nat.two_pow_pos i
    omega
  rw [Nat.mul_comm,Nat.mul_succ]
  omega

theorem low {i j : Nat} (n : Nat) (h : i<j) :
    point j n / 2^i%2=1 := by
  rw [show j=i+(j-i-1+1) by omega,discard]
  have e := indexed (j-i-1+1) n
  rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at e
  omega

theorem high (i j n : Nat) :
    point j n / 2^(j+i)=n/2^i := by
  rw [Nat.pow_add,←Nat.div_div_eq_div_mul,quotient]

namespace Binary
open Queue (body rank launch limit)

theorem sparse (w : Word) (i : Nat) (h : i<3*w.length) :
    (body w / 2^i)%8≠0 := by
  induction w generalizing i with
  | nil => simp at h
  | cons b w ih =>
    rw [List.length_cons] at h
    have l : b.toNat≤1 := by cases b <;> decide
    rw [body]
    match i with
    | 0 | 1 | 2 => omega
    | i+3 =>
      rw [Nat.pow_add,Nat.mul_comm (2^i),←Nat.div_div_eq_div_mul,
        show (4+2*b.toNat+8*body w)/2^3=body w by omega]
      exact ih i (by omega)

theorem blank (j : Nat) (w : Word) (i : Nat) :
    (rank j w / 2^i)%8=0 ↔ limit j w≤i := by
  constructor
  · intro f
    by_cases h : i<j
    · have := low (body w) h
      unfold rank at f
      omega
    rw [rank,show i=j+(i-j) by omega,high] at f
    unfold limit
    by_cases z : j+3*w.length≤i
    · exact z
    exfalso
    exact sparse w (i-j) (by omega) f
  intro h
  have u := Nat.lt_of_lt_of_le (Queue.below j w) (Nat.pow_le_pow_right (by decide) h)
  rw [Nat.div_eq_of_lt u]

theorem half (j : Nat) (w : Word) : 2^(limit j w)<2*launch j w := by
  let k := limit j w
  by_cases z : k=0
  · have := (Queue.range j w).1
    change 2^k<_
    rw [z];omega
  have t : 2^(k-1)≤rank j w := by
    by_cases h : 2^(k-1)≤rank j w
    · exact h
    have b := (blank j w (k-1)).mp (by rw [Nat.div_eq_of_lt (by omega)])
    unfold k at *;omega
  change 2^k<2*(rank j w+1)
  rw [show k=k-1+1 by omega,Nat.pow_succ]
  omega

end Binary

namespace Hex
open Ring (body digit scale launch)

def n (j : Nat) (w : Word) := point (4*j) (body w)

theorem index (j : Nat) (w : Word) : n j w+1=launch j w := indexed ..

theorem shifted (i : Nat) (b : Bool) (w : Word) :
    body (b::w)/scale (i+1)=body w/scale i := by
  have h := Ring.digits b w.head?
  rw [Ring.stepScale,Nat.mul_comm,←Nat.div_div_eq_div_mul,body,
    show (digit b w.head?+16*body w)/16=body w by omega]

theorem terminated (w : Word) (i : Nat) :
    body w/scale i%13=12 ↔ i=w.length := by
  induction w generalizing i with
  | nil =>
    cases i with
    | zero => decide
    | succ i =>
      rw [Ring.stepScale,body,Nat.div_eq_of_lt (by have := Ring.positive i;omega)]
      simp
  | cons b w ih =>
    cases i with
    | zero =>
      rw [show scale 0=1 from rfl,Nat.div_one,Ring.reduced,
        List.head?_cons,List.length_cons]
      cases b <;> simp [Ring.headCode]
    | succ i => rw [shifted,ih,List.length_cons,Nat.succ.injEq]

theorem atEnd {i j : Nat} (w : Word) (h : j≤i) :
    n j w / scale i%13=12 ↔ i=j+w.length := by
  rw [n,scale,show 4*i=4*j+4*(i-j) by omega,high]
  change body w/scale (i-j)%13=12 ↔ _
  rw [terminated];omega

theorem tip (j : Nat) (w : Word) : n j w / scale (j+w.length)=12 := by
  rw [n,scale,Nat.mul_add,high]
  change body w/scale w.length=12
  induction w with
  | nil => decide
  | cons b w ih => rw [List.length_cons,shifted,ih]

end Hex
end Rule30.Rotor.Front.Pair.Compass.Timed
