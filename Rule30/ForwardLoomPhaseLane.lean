import Rule30.ForwardLoomPhaseRun

/-! No false command parses at an aligned post-input strobe,
even at addresses of earlier commands. The extra zero at the
start of each three-bit record is essential here. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue
open Pulse (Word)
open Fast (Clock)

theorem lane (u : Word) (i : Nat) :
    body u%2^(3*i+1)=body u%2^(3*i) := by
  by_cases l : i≤u.length
  · let s := u.take i
    let r := u.drop i
    have len : s.length=i := by simp [s,Nat.min_eq_left l]
    have e : body u=body s+2^(3*i+1)*(body r/2) := by
      have h : u=s++r := (List.take_append_drop ..).symm
      rw [h,append,len,Nat.pow_succ,Nat.mul_assoc,twice]
    have g : body s<2^(3*i) := by rw [←len];exact bounded _
    rw [e,Nat.add_mul_mod_self_left,Nat.pow_succ,Nat.mul_assoc,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt g,Nat.mod_eq_of_lt (by omega)]
  have g := Nat.lt_of_lt_of_le (bounded u)
    (Nat.pow_le_pow_right (by decide) (show 3*u.length≤3*i by omega))
  rw [Nat.pow_succ,Nat.mod_eq_of_lt g,Nat.mod_eq_of_lt (by omega)]

private theorem cancel {u v : Word} {z k : Nat} (a : 2^k ∣ launch 0 u+z)
    (b : 2^k ∣ launch 0 v+z) : body u%2^k=body v%2^k := by
  simp only [formula,Nat.pow_zero,Nat.one_mul] at a b
  apply ForwardLoom.History.cancel (a:=1+z) (Nat.two_pow_pos _)
  rw [show 1+z+body u=body u+1+z by omega,show 1+z+body v=body v+1+z by omega,
    Nat.mod_eq_zero_of_dvd a,Nat.mod_eq_zero_of_dvd b]

theorem separates {u w : Word} {z i j : Nat} (a : u.length≤j)
    (b : w.length≤j) (h : 2^(3*j) ∣ launch 0 u+z)
    (e : (launch 0 w+z)%2^(3*i+1)=2^(3*i)) : u=w := by
  have d : 2^(3*i) ∣ launch 0 w+z := by
    apply Nat.dvd_of_mod_eq_zero
    rw [←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 3*i≤3*i+1)),e,Nat.mod_self]
  by_cases l : i<j
  · have c := cancel (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 3*i≤3*j)) h) d
    have y : (launch 0 u+z)%2^(3*i+1)=(launch 0 w+z)%2^(3*i+1) := by
      simp only [formula,Nat.pow_zero,Nat.one_mul]
      rw [Nat.add_assoc,Nat.add_assoc,←Nat.mod_add_mod,←Nat.mod_add_mod (body w),
        lane,lane,c]
    have x := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 3*i+1≤3*j)) h
    rw [Nat.mod_eq_zero_of_dvd x,e] at y
    exact False.elim ((Nat.ne_of_gt (Nat.two_pow_pos _)) y.symm)
  have g := cancel h (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 3*j≤3*i)) d)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bounded u)
        (Nat.pow_le_pow_right (by decide) (by omega : 3*u.length≤3*j))),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bounded w)
        (Nat.pow_le_pow_right (by decide) (by omega : 3*w.length≤3*j)))] at g
  apply Fast.tape
  rw [g]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bounded w)
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.Rotor.Front.Pair.Compass.Queue
