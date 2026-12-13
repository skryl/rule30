import Rule30.Plan.PackedInput

/-! A successful mask computation covers every pair of input blocks. -/
namespace Rule30.Plan.Packed

variable {p l b h z o n m : Nat}

private theorem found (ok : revisit p l b m n = true) (i : Nat) (bad : m.testBit i = true) :
    retry p l b (i%32) (i/32) = true := by
  induction n generalizing m with
  | zero =>
    simp only [revisit, beq_iff_eq] at ok
    simp [ok] at bad
  | succ n ih =>
    by_cases e : m = 0
    · simp [e] at bad
    simp only [revisit, beq_iff_eq, e, if_false, Bool.and_eq_true] at ok
    by_cases lane : top m (b+5) = i
    · exact lane ▸ ok.1
    apply ih ok.2
    simp [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, lane, bad]

private theorem second {x y : Row} (per : p = 3 ∨ p = 4) (pos : 0 < b)
    (ho : o < 2^b) (distinct : z ≠ o) (zero : Front p l b h z z x) (one : Front p l b h o z y)
    (ok : retry p l b h z = true) (target : Row) :
    Shows x target ∨ Shows y target := by
  let L := 2^b
  let a := fun k => constant L (h.testBit k)
  let s := fun k => constant L (z.testBit k)
  have aok : ∀ k < 5, (a k).testBit o = h.testBit k := fun k _ => constant_bit ho _
  have sok : ∀ k < b, (s k).testBit o = z.testBit k := fun k _ => constant_bit ho _
  have vok : ∀ k < b, (variableMask k b).testBit o = o.testBit k := fun _ hk => variable_bit ho hk
  apply coverage_sound ho (batch_tracks per pos ho zero aok sok sok)
    (batch_tracks per pos ho one aok vok sok)
  have hit := congrArg (fun v : Nat => v.testBit o) (beq_iff_eq.mp ok)
  simpa [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, distinct, ho, a, s, L] using hit

theorem check_sound {x y : Row} (per : p = 3 ∨ p = 4) (pos : 0 < b)
    (hh : h < 32) (hz : z < 2^b) (ho : o < 2^b) (distinct : z ≠ o)
    (zero : Front p l b h z z x) (one : Front p l b h o z y)
    (ok : check p l b = true) (target : Row) :
    Shows x target ∨ Shows y target := by
  let i := 32*z+h
  let L := 2^(b+5)
  have hj : i < L := by unfold L i; rw [Nat.pow_add]; omega
  by_cases bad : (uncovered p l b).testBit i = true
  · have again := found ok i bad
    rw [show i%32 = h by unfold i; omega, show i/32 = z by unfold i; omega] at again
    exact second per pos ho distinct zero one again target
  let a := fun k => variableMask k (b+5)
  let s := fun k => variableMask (5+k) (b+5)
  have digits (k : Nat) : i.testBit k = if k < 5 then h.testBit k else z.testBit (k-5) :=
    Nat.testBit_two_pow_mul_add z (i := 5) hh k
  have aok : ∀ k < 5, (a k).testBit i = h.testBit k := by
    intro k hk
    unfold a
    rw [variable_bit hj (by omega), digits, if_pos hk]
  have sok : ∀ k < b, (s k).testBit i = z.testBit k := by
    intro k hk
    unfold s
    rw [variable_bit hj (by omega), digits, if_neg (by omega), Nat.add_sub_cancel_left]
  have tr := batch_tracks per pos hj zero aok sok sok
  have hit : (coverage L (batch L p l b a s s) (batch L p l b a s s)).testBit i = true := by
    simpa [uncovered, Nat.testBit_xor, hj, a, s, L] using bad
  have twice := coverage_sound hj tr tr hit target
  exact Or.inl (twice.elim id id)

end Rule30.Plan.Packed
