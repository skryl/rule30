import Rule30.WatchHeadCanalBetweenTable

/-! The 65,536 lanes cover all possible hidden neighbor traces, including
ones which would violate the usual quiet two-site test. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Between

variable {i j n : Nat}

private theorem outside (h : 2^n≤j ∨ n≤i) : (stripe i n).testBit j=false := by
  induction n generalizing j with
  | zero => simp [stripe]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [stripe,Nat.testBit_or,Nat.testBit_shiftLeft,ih (by omega),Bool.false_or]
    split
    · subst i
      rw [mask,Nat.testBit_two_pow_sub_one,decide_eq_false (show ¬ j-2^n<2^n by omega),Bool.and_false]
    rw [ih (by omega),Bool.and_false]

theorem lanes (f : Nat → Bool) (n : Nat) :
    ∃ j<2^n, ∀ i<n, (stripe i n).testBit j=f i := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨j,d,r⟩ := ih
    rw [Nat.pow_succ]
    cases a : f n with
    | false =>
      refine ⟨j,by omega,?_⟩
      intro i l
      rw [stripe,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega),
        Bool.false_and,Bool.or_false]
      by_cases e : i=n
      · subst i
        exact (outside (Or.inr (Nat.le_refl _))).trans a.symm
      exact r i (by omega)
    | true =>
      refine ⟨2^n+j,by omega,?_⟩
      intro i l
      rw [stripe,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),
        Bool.true_and,Nat.add_sub_cancel_left,outside (Or.inl (by omega)),Bool.false_or]
      split
      · subst i
        rw [mask,Nat.testBit_two_pow_sub_one,decide_eq_true d,a]
      exact r i (by omega)

set_option exponentiation.threshold 65536 in
theorem uniform (h : j<2^16) (v : Bool) : (all v).testBit j=v := by
  cases v with
  | false => simp [all]
  | true =>
    change (2^(2^16)-1:Nat).testBit j = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true h]

structure Seen (x : Row) (b : Int) : Prop where
  east : ∀ t≤65, run x t b=clock t
  west : ∀ t<65, run x t (b-41)=clock (t+1)

variable {x : Row} {b : Int} {t : Nat}

theorem Seen.high (s : Seen x b) (h : t<65) (p : clock t=true) :
    run x t (b-1) = !(clock (t+1)) := by
  have q := s.east (t+1) h
  rw [run,Rule30.step,s.east t (by omega),p,localRule,Bool.true_or] at q
  rw [←q]
  cases run x t (b-1) <;> rfl

def Choice (x : Row) (b : Int) (j : Nat) :=
  j<2^16 ∧ ∀ t<40, (neighbor t).testBit j=run x t (b-1)

theorem Seen.pick (s : Seen x b) : ∃ j, Choice x b j := by
  obtain ⟨j,h,v⟩ := lanes (fun k => run x (spot k) (b-1)) 16
  refine ⟨j,h,?_⟩
  intro t l
  unfold neighbor
  split
  · rename_i u
    rw [uniform h,s.high (by omega) u]
  have e : ∀ i : Fin 40, ¬clock i.val=true → index i.val<16 ∧ spot (index i.val)=i.val := by decide +kernel
  obtain ⟨a,f⟩ := e ⟨t,l⟩ (by assumption)
  rw [v _ a,f]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Between
