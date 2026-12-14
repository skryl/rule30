import Rule30.CompassMembership

/-!
The switches update low bits before higher bits. At each switch
the current bit is toggled exactly when one of its next two bits
is set. Thus all words undergo the same simultaneous E update.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Cases

variable {s x i n : Nat}

theorem set_index (h : x.testBit i=false) :
    x ^^^ 2^i=x+2^i := by
  induction i generalizing x with
  | zero =>
    have a := Nat.mod_two_eq_zero_iff_testBit_zero.mpr h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    cases j with
    | zero => rw [h,Nat.add_comm,Nat.testBit_two_pow_add_eq,h];decide
    | succ j =>
      rw [Nat.pow_zero,Nat.testBit_succ,Nat.testBit_succ,show (x+1)/2=x/2 by omega,
        decide_eq_false (by omega : ¬0=j+1),Bool.xor_false]
  | succ i ih =>
    rw [Nat.testBit_succ] at h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    cases j with
    | zero => rw [Nat.add_comm x,Nat.testBit_two_pow_add_gt (by omega),
        decide_eq_false (by omega : ¬i+1=0),Bool.xor_false]
    | succ j =>
      have a := congrArg (fun z : Nat => z.testBit j) (ih h)
      simp only [Nat.testBit_xor,Nat.testBit_two_pow] at a
      rw [Nat.pow_succ,Nat.testBit_succ,Nat.testBit_succ,show (x+2^i*2)/2=x/2+2^i by omega]
      simpa using a

def nearby (x i : Nat) := x.testBit (i+1) || x.testBit (i+2)

theorem Mem.switch (h : Mem s x) (hx : x<2^n) (hi : i+2<n) :
    Mem (Cases.switch s n i) (if nearby x i then x ^^^ 2^i else x) := by
  let m := Cases.band n (i+1) ||| Cases.band n (i+2)
  have q : m.testBit x=nearby x i := by
    rw [Nat.testBit_or,band_at (by omega),band_at hi,decide_eq_true hx]
    rfl
  unfold Cases.switch
  split
  · rename_i e
    have a := h.inter (show Mem m x from q.trans e)
    cases b : x.testBit i with
    | false =>
      rw [set_index b]
      exact ((a.band (by omega : i<n) hx b).up _).right _ |>.left _
    | true =>
      have r : Mem (Cases.band n i) x := by
        rw [Mem,band_at (by omega),decide_eq_true hx,b];rfl
      have k : (x ^^^ 2^i)+2^i=x := by
        have d : (x ^^^ 2^i).testBit i=false := by
          rw [Nat.testBit_xor,b,Nat.testBit_two_pow_self];rfl
        rw [←set_index d,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
      apply Mem.right
      apply Mem.down
      rw [k]
      exact a.inter r
  rename_i e
  have a : Mem (drop s m) x := by
    unfold Mem drop at *
    rw [Nat.testBit_xor,Nat.testBit_and,q,h,Bool.eq_false_iff.mpr e]
    rfl
  exact (a.left _).left _

def part (x i : Nat) := x ^^^ (((x>>>1) ||| (x>>>2)) % 2^i)

theorem part_bit (x i j : Nat) :
    (part x i).testBit j=(x.testBit j ^^ (decide (j<i) && nearby x j)) := by
  rw [part,Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight,Nat.add_comm 1,Nat.add_comm 2]
  rfl

theorem part_next (x i : Nat) :
    (if nearby (part x i) i then part x i ^^^ 2^i else part x i)=part x (i+1) := by
  rw [show nearby (part x i) i=nearby x i by
    unfold nearby
    rw [part_bit,part_bit,decide_eq_false (by omega : ¬i+1<i),decide_eq_false (by omega : ¬i+2<i)]
    simp]
  apply Nat.eq_of_testBit_eq
  intro j
  split <;> rename_i e
  · rw [Nat.testBit_xor,Nat.testBit_two_pow,part_bit,part_bit]
    by_cases p : i=j
    · subst j;simp [e]
    simp [p,show j<i+1 ↔ j<i by omega]
  rw [part_bit,part_bit]
  by_cases p : i=j
  · subst j;simp [e]
  simp [show j<i+1 ↔ j<i by omega]

theorem Mem.part (h : Mem s x) (hx : x<2^(n+2)) (hi : i≤n) :
    Mem (Cases.sweep s (n+2) i) (Cases.part x i) := by
  induction i with
  | zero => simpa [Cases.part,Cases.sweep,Nat.mod_one] using h
  | succ i ih =>
    have lt : Cases.part x i<2^(n+2) := Nat.xor_lt_two_pow hx
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have a := (ih (by omega)).switch lt (by omega : i+2<n+2)
    rwa [part_next] at a

theorem Mem.output (h : Mem s (x % 2^(n+2))) :
    Mem (Cases.clip (Cases.clip (sweep s (n+2) n) (n+1)) n) (E x % 2^n) := by
  have a := h.part (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.le_refl n)
  have r : Cases.part (x % 2^(n+2)) n % 2^n=E x % 2^n := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases e : j<n
    · rw [part_bit,E_bit,nearby,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
        Nat.testBit_mod_two_pow,decide_eq_true e,decide_eq_true (by omega : j<n+2),
        decide_eq_true (by omega : j+1<n+2),decide_eq_true (by omega : j+2<n+2)]
      rfl
    simp [e]
  rw [←r]
  apply Mem.clip
  apply Mem.clip
  have lt : Cases.part (x % 2^(n+2)) n<2^(n+1+1) :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [Nat.mod_eq_of_lt lt]
  exact a

end Rule30.Rotor.Front.Pair.Compass.Cases
