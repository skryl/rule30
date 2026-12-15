import Rule30.DoubleTapeThreeShortLane

/-! Truth tables for each output coordinate. Rows are numbered by
their eight target trits, first entry least significant. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Short
open Rule30.Two
set_option Elab.async false

def copies (u w : Nat) := u ||| (u <<< w) ||| (u <<< (2*w))

def width (k n : Nat) := 3^(n+1)*k

def stripe (k d : Nat) : Nat → Nat
  | 0 => (2^k-1) <<< (d*k)
  | n+1 => copies (stripe k d n) (width k n)

private theorem chunk (i k d : Nat) (h : 0<k) :
    i/k=d ↔ d*k≤i ∧ i<d*k+k := by
  have a := Nat.le_div_iff_mul_le h (x:=d) (y:=i)
  have b := Nat.div_lt_iff_lt_mul h (x:=i) (y:=d+1)
  rw [Nat.add_mul,Nat.one_mul] at b
  omega

private theorem shifts (k n i : Nat) (h : 0<k) (p : width k n≤i) :
    i/k=(i-width k n)/k+3^(n+1) := by
  have u := Nat.add_mul_div_right (i-width k n) (3^(n+1)) h
  rw [←show width k n=3^(n+1)*k from rfl,Nat.sub_add_cancel p] at u
  exact u

theorem stripeAt (k d n i : Nat) (h : 0<k) (hd : d<3) :
    (stripe k d n).testBit i=true ↔ i<width k n ∧ i/k%3=d := by
  induction n generalizing i with
  | zero =>
    simp only [stripe,width,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true,decide_eq_true_eq,Nat.zero_add,Nat.pow_one]
    have a : i/k<3 ↔ i<3*k := Nat.div_lt_iff_lt_mul h
    have b := chunk i k d h
    have e : d*k+k≤3*k := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right k (show d+1≤3 by omega)
    by_cases u : i/k<3
    · rw [Nat.mod_eq_of_lt u]
      omega
    omega
  | succ n ih =>
    have e : width k (n+1)=3*width k n := by
      unfold width
      rw [Nat.pow_succ,Nat.mul_comm _ 3,Nat.mul_assoc]
    simp only [stripe,copies,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,ih,e]
    by_cases a : width k n≤i
    · have s := shifts k n i h a
      rw [Nat.pow_succ] at s
      by_cases b : 2*width k n≤i
      · have t := shifts k n (i-width k n) h (by omega)
        rw [Nat.pow_succ, Nat.sub_sub,←Nat.two_mul] at t
        omega
      omega
    omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Short
