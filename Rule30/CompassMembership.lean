import Rule30.CompassCases

/-!
Basic membership facts for the finite set implementation. Doubling a
word index inserts a zero at its low end. Moving that zero one place at
a time lets all members of the set be doubled simultaneously.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Cases

def Mem (s x : Nat) := s.testBit x=true

variable {s q x y i n k : Nat}

theorem low (s x : Nat) : (all s).testBit x=decide (x<s) := by
  rw [all,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]

theorem band_at (hi : i<n) (x : Nat) :
    (band n i).testBit x=(decide (x<2^n) && x.testBit i) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [band,Nat.pow_succ]
    by_cases eq : i=n
    · subst i
      rw [if_pos rfl,Nat.testBit_shiftLeft,low]
      by_cases a : x<2^n
      · rw [decide_eq_false (by omega : ¬x≥2^n),Nat.testBit_lt_two_pow a]
        simp
      by_cases b : x<2^n*2
      · have e : x.testBit n=true := by
          rw [show x=2^n+(x-2^n) by omega,Nat.testBit_two_pow_add_eq,
            Nat.testBit_lt_two_pow (by omega)]
          rfl
        rw [e,decide_eq_true (by omega : x≥2^n),
          decide_eq_true (by omega : x-2^n<2^n),decide_eq_true b]
      rw [decide_eq_false b,decide_eq_false (by omega : ¬x-2^n<2^n)]
      simp
    rw [if_neg eq]
    dsimp only
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,ih (by omega),ih (by omega)]
    by_cases a : x<2^n
    · simp [a,show ¬x≥2^n by omega,show x<2^n*2 by omega]
    rw [decide_eq_false a,decide_eq_true (by omega : x≥2^n),
      show (x-2^n).testBit i=x.testBit i by
        conv => rhs;rw [show x=2^n+(x-2^n) by omega]
        rw [Nat.testBit_two_pow_add_gt (by omega)]]
    simp [show x-2^n<2^n ↔ x<2^n*2 by omega]

theorem Mem.band (h : Mem s x) (hi : i<n) (hx : x<2^n) (e : x.testBit i=false) :
    Mem (drop s (Cases.band n i)) x := by
  unfold Mem drop at *
  rw [Nat.testBit_xor,Nat.testBit_and,band_at hi,decide_eq_true hx,e,h]
  rfl

theorem Mem.left (h : Mem s x) (q : Nat) : Mem (s ||| q) x := by
  unfold Mem at *
  rw [Nat.testBit_or,h,Bool.true_or]

theorem Mem.right (h : Mem s x) (q : Nat) : Mem (q ||| s) x := by
  unfold Mem at *
  rw [Nat.testBit_or,h,Bool.or_true]

theorem Mem.inter (h : Mem s x) (e : Mem q x) : Mem (s &&& q) x := by
  unfold Mem at *
  rw [Nat.testBit_and,h,e]
  rfl

theorem Mem.up (h : Mem s x) (k : Nat) : Mem (s <<< k) (x+k) := by
  unfold Mem at *
  rw [Nat.testBit_shiftLeft,Nat.add_sub_cancel,h,decide_eq_true (by omega : x+k≥k)]
  rfl

theorem Mem.down (h : Mem s (x+k)) : Mem (s >>> k) x := by
  unfold Mem at *
  rw [Nat.testBit_shiftRight,Nat.add_comm k,h]

theorem alternatives (x n : Nat) :
    x%2^(n+1) = x%2^n ∨ x%2^(n+1) = x%2^n+2^n := by
  have a := Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by omega : n≤n+1))
  have b := Nat.mod_lt x (Nat.two_pow_pos (n+1))
  rw [Nat.pow_succ] at b
  let y := x%2^(n+1)
  by_cases e : y<2^n
  · rw [←a];exact Or.inl (Nat.mod_eq_of_lt e).symm
  have c : y%2^n=y-2^n := by
    have h : y<2^n*2 := by unfold y;rw [Nat.pow_succ];exact b
    conv => lhs;rw [show y=y-2^n+2^n by omega]
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rw [←a]
  exact Or.inr (show y=y%2^n+2^n by omega)

theorem Mem.grow (h : Mem s (x%2^n)) (k : Nat) :
    Mem (Cases.grow s n k) (x%2^(n+k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Cases.grow,←Nat.add_assoc]
    rcases alternatives x (n+k) with a|a
    · rw [a];exact ih.left _
    rw [a];exact (ih.up _).right _

theorem Mem.clip (h : Mem s (x%2^(n+1))) : Mem (Cases.clip s n) (x%2^n) := by
  apply Mem.inter
  · rcases alternatives x n with a|a
    · rw [a] at h;exact h.left _
    rw [a] at h;exact h.down.right _
  rw [Mem,low,decide_eq_true (Nat.mod_lt x (Nat.two_pow_pos n))]

def hole (x i : Nat) := x+(x-x%2^i)

theorem hole_lt (lt : x<2^n) (i : Nat) : hole x i<2^(n+1) := by
  rw [hole,Nat.pow_succ]
  omega

theorem hole_bit (x i : Nat) : (hole x i).testBit i=false := by
  have q := Nat.mod_add_div x (2^i)
  have m : x%2^i<2^i := Nat.mod_lt _ (Nat.two_pow_pos _)
  have v : hole x i=2^(i+1)*(x/2^i)+x%2^i := by
    rw [hole,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm]
    omega
  rw [v,Nat.testBit_two_pow_mul_add _ (Nat.lt_trans m (by rw [Nat.pow_succ];omega)),
    if_pos (by omega),Nat.testBit_lt_two_pow m]

theorem hole_step (x i : Nat) :
    hole x i=hole x (i+1) ∨ hole x i=hole x (i+1)+2^i := by
  unfold hole
  have := Nat.mod_le x (2^(i+1))
  rcases alternatives x i with m|m <;> omega

theorem hole_start (lt : x<2^n) : hole x n=x := by
  rw [hole,Nat.mod_eq_of_lt lt,Nat.sub_self,Nat.add_zero]

theorem hole_end (x : Nat) : hole x 0=2*x := by
  rw [hole,Nat.pow_zero,Nat.mod_one,Nat.sub_zero];omega

end Rule30.Rotor.Front.Pair.Compass.Cases
