import Rule30.QuickStopFreeFreshFold

/-! Project the two auxiliary bits away. First forget the eastern
bit by merging the two halves. Then select the low bit forced by
the western neighbor and remove it by moving the blocks together. -/
namespace Rule30.Quick.Stop.Free.Port.Fresh

variable {x p y j r n z d : Nat}

def address (r p : Nat) := p + 2^r * (p/2^r)

private theorem address_bit (r p : Nat) : (address r p).testBit r=false := by
  have e : address r p=2^(r+1)*(p/2^r)+(p%2^r) := by
    rw [address,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    have h := Nat.mod_add_div p (2^r)
    omega
  have a : p%2^r<2^r := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [e,Nat.testBit_two_pow_mul_add _ (Nat.lt_trans a
    (Nat.pow_lt_pow_of_lt (by decide) (by omega))),if_pos (by omega)]
  exact Nat.testBit_lt_two_pow a

private theorem address_lt (a : p<2^n) (r : Nat) : address r p<2^(n+1) := by
  rw [address,Nat.pow_succ]
  have h := Nat.mod_add_div p (2^r)
  omega

private theorem address_step (r p : Nat) :
    address r p=address (r+1) p ∨ address r p=2^r+address (r+1) p := by
  let q := p/2^r
  have e : 2^r*q=2^r*(q%2) + 2^r*2*(q/2) := by
    rw [Nat.mul_assoc (2^r) 2,←Nat.mul_add,Nat.mod_add_div]
  rw [address,address,Nat.pow_succ,←Nat.div_div_eq_div_mul]
  rcases Nat.mod_two_eq_zero_or_one q with h|h
  · rw [h,Nat.mul_zero,Nat.zero_add] at e
    exact Or.inl (congrArg (p+·) e)
  rw [h,Nat.mul_one] at e
  unfold q at e
  exact Or.inr (by omega)

private theorem squeeze_aux (a : p<2^n) (e : z.testBit (2*p)=true) (h : r≤n) :
    (squeeze n z r).testBit (address r p)=true := by
  induction r with
  | zero =>
    rw [squeeze,Nat.testBit_and,even_bit (address_lt a _) (by omega) (address_bit _ _)]
    simpa [address,Nat.two_mul] using e
  | succ r ih =>
    rw [squeeze,Nat.testBit_and,even_bit (address_lt a _) (by omega) (address_bit _ _),
      Bool.and_true,Nat.testBit_or,Nat.testBit_shiftRight]
    have g := ih (by omega)
    rcases address_step r p with w|w <;> rw [w] at g <;> simp [g]

theorem squeeze_bit (a : p<2^n) (e : z.testBit (2*p)=true) :
    (squeeze n z n).testBit p=true := by
  simpa [address,Nat.div_eq_of_lt a] using squeeze_aux a e (Nat.le_refl _)

theorem pre_bit (a : p<2^n) (u : y<2^n)
    (w : z<2^(n+2)) (l : z%2^(n+1)=2*p+d) (e : x.testBit y=true)
    (c : ∀ i, i<n → y.testBit i=
      localRule (z.testBit i) (z.testBit (i+1)) (z.testBit (i+2))) :
    (pre n x d).testBit p=true := by
  have f : (fold n x n).testBit z=true := by
    apply fold_bit (Nat.le_refl _) w u e
    intro i hi
    simp [c i hi]
  have b : d+2*p<2^(n+1) := by rw [Nat.pow_succ];omega
  have q : z=d+2*p ∨ z=2*2^n+(d+2*p) := by
    rw [Nat.pow_succ] at w
    by_cases m : z<2^(n+1)
    · rw [Nat.mod_eq_of_lt m] at l
      exact Or.inl (by omega)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt m)
    rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)] at l
    rw [Nat.pow_succ]
    exact Or.inr (by omega)
  have e0 : x≠0 := by intro k;rw [k,Nat.zero_testBit] at e;contradiction
  rw [pre,if_neg e0]
  apply squeeze_bit a
  rw [Nat.testBit_shiftRight,Nat.testBit_and,full,Nat.testBit_two_pow_sub_one,
    decide_eq_true b,Bool.and_true,Nat.testBit_or,Nat.testBit_shiftRight]
  rcases q with v|v <;> rw [v] at f <;> simp [f]

end Rule30.Quick.Stop.Free.Port.Fresh
