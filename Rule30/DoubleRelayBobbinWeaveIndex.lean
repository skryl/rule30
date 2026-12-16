import Rule30.DoubleRelayBobbinWeaveIndexDefs

/-! Binary pointer arithmetic for a doubling array. A finite automaton
takes one broadcast bit and one local address bit on each round. Its
two Boolean fields mean equal and successor on the prefix read so far. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Index
set_option Elab.async false

theorem extend (k x : Nat) :
    reverse (k+1) x=2*reverse k x+(x.testBit k).toNat := by
  induction k generalizing x with
  | zero =>
    rw [reverse,reverse,reverse,Nat.testBit_to_div_mod]
    by_cases h : x%2=1 <;> simp [h] <;> omega
  | succ k ih =>
    rw [reverse,ih,reverse,Nat.testBit_add_one,Nat.pow_succ,
      Nat.mul_comm (2^k) 2,Nat.mul_assoc 2]
    omega

theorem fit (k x : Nat) : reverse k x<2^k := by
  induction k with
  | zero => exact Nat.zero_lt_succ _
  | succ k ih =>
    rw [extend,Nat.pow_succ]
    cases x.testBit k <;> simp <;> omega

theorem bound (k x : Nat) (_l : x<2^k) : reverse k x<2^k := fit k x

theorem double (k x : Nat) (l : x<2^k) : reverse (k+1) x=2*reverse k x := by
  rw [extend,Nat.testBit_lt_two_pow l];rfl

theorem mirror (k x j : Nat) (l : j<k) :
    (reverse k x).testBit j=x.testBit (k-1-j) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [extend]
    cases j with
    | zero =>
      rw [Nat.sub_zero,Nat.add_sub_cancel,Nat.testBit_to_div_mod]
      cases h : x.testBit k <;> simp <;> omega
    | succ j =>
      rw [Nat.testBit_succ,show (2*reverse k x+(x.testBit k).toNat)/2=reverse k x by
        cases x.testBit k <;> simp <;> omega,ih j (by omega)]
      congr 1
      omega

theorem involution (k x : Nat) (l : x<2^k) : reverse k (reverse k x)=x := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<k
  · rw [mirror _ _ _ h,mirror _ _ _ (by omega),show k-1-(k-1-j)=j by omega]
  have m := Nat.pow_le_pow_right (by decide : 0<2) (show k≤j by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (fit _ _) m),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l m)]

theorem identical (k x y : Nat) (l : x<2^k) (r : y<2^k) :
    reverse k x=reverse k y ↔ x=y := by
  constructor
  · intro e
    rw [←involution k x l,e,involution _ _ r]
  exact fun h => h ▸ rfl

theorem nil (k : Nat) : reverse k 0=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [double k 0 (Nat.two_pow_pos _),ih]

theorem zero (k x : Nat) (l : x<2^k) : reverse k x=0 ↔ x=0 := by
  rw [←nil k,identical _ _ _ l (Nat.two_pow_pos _),nil]

private theorem push (m n : Nat) (b c : Bool) :
    feed (decide (m=n),decide (n=m+1)) b c =
      (decide (2*m+b.toNat=2*n+c.toNat),decide (2*n+c.toNat=2*m+b.toNat+1)) := by
  cases b <;> cases c <;> simp [feed] <;> omega

theorem state (x j k : Nat) : run x j k=
    (decide (reverse k x=reverse k j),decide (reverse k j=reverse k x+1)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run,ih,push,extend,extend]

theorem inc (k x j : Nat) (l : x+1<2^k) (r : j<2^k) :
    accept (run (reverse k x) j k)=decide (j=reverse k (x+1)) := by
  rw [accept,state,involution _ _ (show x<2^k by omega)]
  have a := identical k (reverse k j) (x+1) (fit _ _) l
  rw [involution _ _ r] at a
  exact decide_eq_decide.mpr a.symm

theorem dec (k x j : Nat) (l : x<2^k) (n : 0<x) (r : j<2^k) :
    accept (run j (reverse k x) k)=decide (j=reverse k (x-1)) := by
  rw [accept,state,involution _ _ l]
  have a := identical k (reverse k j) (x-1) (fit _ _) (by omega)
  rw [involution _ _ r] at a
  apply decide_eq_decide.mpr
  rw [a];omega

end Rule30.DoubleRelay.Bobbin.Weave.Index
