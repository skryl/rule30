import Rule30.WatchHeadCanalAgeWrites

/-! Reading the elapsed strobe count in octal from the low end,
1 and 3 encode consumed ones and zeros, 7 records an already
exhausted original tape, and the first even digit gives the
index of the current command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age
open Compass.Pulse (Word)

variable {w v : Word} {k u i : Nat}

theorem quotient (h : launch 0 w+u=launch (3*k) v) (q : i≤k) :
    u/2^(3*i)+body (w.drop i)+1=2^(3*(k-i))*(body v+1) := by
  let M := 2^(3*i)
  let z := 2^(3*(k-i))*(body v+1)
  let b := body (w.drop i)+1
  let r := M-(body (w.take i)+1)
  have p : 0<M := Nat.two_pow_pos _
  have l : body (w.take i)<M := Nat.lt_of_lt_of_le (bounded _)
    (Nat.pow_le_pow_right (by decide) (by rw [List.length_take];omega))
  have d : r<M := by unfold r;omega
  rw [formula,formula,Nat.pow_zero,Nat.one_mul,split w i,
    show 3*k=3*i+3*(k-i) by omega,Nat.pow_add,Nat.mul_assoc] at h
  have f : M*b+u=M*z+r := by
    unfold b r
    rw [Nat.mul_succ]
    change body (w.take i)+M*body (w.drop i)+1+u=M*z at h
    omega
  have c : b≤z := by
    by_cases m : b≤z
    · exact m
    have e := Nat.mul_le_mul_left M (by omega : z+1≤b)
    rw [Nat.mul_succ] at e
    omega
  have a : u=M*(z-b)+r := by
    rw [Nat.mul_sub_left_distrib]
    have e := Nat.mul_le_mul_left M c
    omega
  change u/M+body (w.drop i)+1=z
  rw [a,Nat.mul_add_div p,Nat.div_eq_of_lt d]
  unfold b at *
  omega

def digit (u i : Nat) := u/2^(3*i)%8

theorem priorDigit (h : launch 0 w+u=launch (3*k) v) (q : i<k) :
    digit u i=match (w.drop i).head? with
      | none => 7
      | some false => 3
      | some true => 1 := by
  have a := quotient h (Nat.le_of_lt q)
  obtain ⟨t,e⟩ := Nat.pow_dvd_pow 2 (by omega : 3≤3*(k-i))
  rw [e,Nat.mul_assoc,show 2^3=8 by decide] at a
  unfold digit
  cases b : w.drop i with
  | nil => rw [b,body] at a;simp;omega
  | cons x xs =>
    rw [b,body] at a
    cases x <;> simp [Bool.toNat] at * <;> omega

theorem firstEven (h : launch 0 w+u=launch (3*k) v) :
    (∀ i<k, digit u i%2=1) ∧ digit u k%2=0 := by
  constructor
  · intro i q
    rw [priorDigit h q]
    split <;> decide
  have a := quotient h (Nat.le_refl _)
  rw [Nat.sub_self,Nat.mul_zero,Nat.pow_zero,Nat.one_mul] at a
  have f := twice (w.drop k)
  have g := twice v
  unfold digit
  omega

theorem liveDigit {p : CTS.Program} (h : edge p w k u) :
    digit u k=6 ↔ w.length≤k ∧ (current p w k).head?=some true := by
  have a := quotient h (Nat.le_refl _)
  rw [Nat.sub_self,Nat.mul_zero,Nat.pow_zero,Nat.one_mul] at a
  unfold digit
  by_cases q : w.length≤k
  · rw [List.drop_eq_nil_of_le q,body] at a
    cases e : current p w k with
    | nil => rw [e,body] at a;simp;omega
    | cons b v =>
      rw [e,body] at a
      cases b <;> simp [Bool.toNat] at * <;> omega
  rw [reading p w (by omega),Queue.append] at a
  obtain ⟨t,e⟩ := Nat.pow_dvd_pow 2 (by rw [List.length_drop];omega : 3≤3*(w.drop k).length)
  rw [e,show 2^3=8 by decide,Nat.mul_assoc] at a
  exact iff_of_false (by omega) (fun g => q g.1)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age
