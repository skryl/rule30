import Rule30.QuickStopFreeTwentyWords

/-! Every actual period-eleven candidate has an index in
the packed computation. Index u chooses the first block.
Bit i represents the other two blocks. -/
namespace Rule30.Quick.Stop.Free.Port.Lag20

variable {x : Row} {u i t n : Nat}

private theorem atSpread {j k : Nat} (f : Nat → Nat) (h : ∀ m,f m<2^63)
    (l : j<n) (m : k<63) :
    (spread f n).testBit (63*(n-1-j)+k)=(f j).testBit k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [spread,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases a : j=n
    · subst j
      rw [show 63*(n+1-1-n)+k=k by omega,decide_eq_false (by omega)]
      rfl
    rw [decide_eq_true (by omega),Bool.true_and,
      show 63*(n+1-1-j)+k-63=63*(n-1-j)+k by omega,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h n) (Nat.pow_le_pow_right (by decide)
        (show 63≤63*(n+1-1-j)+k by omega))),Bool.or_false,ih (by omega)]

set_option exponentiation.threshold 10000
theorem all (l : i<width) : allBits.testBit i=true := by
  rw [allBits,Nat.testBit_two_pow_sub_one];exact decide_eq_true l

theorem light (l : i<width) (b : Bool) : (lamp b).testBit i=b := by
  cases b
  · simp [lamp]
  exact all l

def Match (x : Row) (u i : Nat) :=
  ∀ t<11,∀ c,c<2 ∨ (c<3 ∧ t<6) →
    (mask u t c).testBit i=(item x (decide (t<6)) t).testBit c

theorem matching (h : Cycles x) :
    ∃ u i,u<63 ∧ i<width ∧ Match x u i := by
  obtain ⟨u,l,a⟩ := firstHalf h (by decide : 0≤3)
  obtain ⟨v,m,b⟩ := firstHalf h (by decide : 3≤3)
  obtain ⟨w,r,c⟩ := lastHalf h
  let i := 63*(144-1-w)+v
  have y : i<width := by unfold i width;omega
  refine ⟨u,i,l,y,?_⟩
  intro t d q e
  by_cases f : t<3
  · rw [mask,if_pos f,light y,decide_eq_true (by omega),a _ f _ (by omega),Nat.zero_add]
  by_cases g : t<6
  · have v₀ : ∀ j : Fin 9,trip j.val<2^63 := by decide +kernel
    have v₁ : trip (3*(t-3)+q)<2^63 := v₀ ⟨_,by omega⟩
    rw [mask,if_neg f,if_pos g,decide_eq_true g]
    unfold i
    rw [atSpread _ (fun _ => v₁) r m,b _ (by omega) _ (by omega),
      show 3+(t-3)=t by omega]
  rw [mask,if_neg f,if_neg g,decide_eq_false g]
  unfold i
  have v₀ (j : Nat) :
      (if (five (2*(t-6)+q)).testBit j then (2:Nat)^63-1 else 0)<2^63 := by split <;> decide
  rw [atSpread _ v₀ r m,c _ (by omega) _ (by omega),show 6+(t-6)=t by omega]
  split
  · rw [Nat.testBit_two_pow_sub_one,decide_eq_true m,‹(item x false t).testBit q = true›]
  simp_all

private theorem repeated (h : Cycles x) (l : t<48) :
    run x t 20=run x (t%11) 20 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases b : t<11
    · rw [Nat.mod_eq_of_lt b]
    have u := h (t-11) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at u
    rw [←u,ih _ (by omega) (by omega),show (t-11)%11=t%11 by omega]

theorem period (h : Cycles x) (g : Match x u i) (l : t<48) :
    (periodic u t).testBit i=run x t 20 := by
  rw [periodic,g _ (by omega) _ (by omega),(decode _ _ _).1,repeated h l]

theorem edge (h : Cycles x) (g : Match x u i) (l : t<17) :
    (seen u t).testBit i=(!run x t 20 && run x t 21) := by
  by_cases p : t<11
  · rw [seen,if_pos p,Nat.mod_eq_of_lt p,g _ p _ (by omega),(decode _ _ _).2.1]
  rw [seen,if_neg p,g _ (by omega) _ (by omega),(decode _ _ _).2.2,
    decide_eq_true (show t%11<6 by omega),Bool.and_true,show t%11+11=t by omega,
    repeated h (by omega : t<48)]

end Rule30.Quick.Stop.Free.Port.Lag20
