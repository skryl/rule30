import Rule30.Basic

namespace Rule30.Cascade

/-- At tick t the front is at offset+t. Index j counts back from this front. -/
def frame (x : Row) (offset : Int) (t : Nat) (j : Int) : Bool :=
  run x t (offset + (t : Int) - j)

/-- In the moving frame each bit toggles according to its two predecessors. -/
theorem update (x : Row) (offset : Int) (t : Nat) (j : Int) :
    frame x offset (t+1) j =
      (frame x offset t j ^^ (frame x offset t (j-1) || frame x offset t (j-2))) := by
  unfold frame
  rw [run]
  unfold step localRule
  congr 2 <;> first | omega | (congr 1 <;> omega)

/-- A blank half-line to the right stays blank ahead of the front. -/
theorem ahead (x : Row) (offset : Int) (blank : ∀ i, offset < i → x i = false)
    (t : Nat) (j : Int) (hj : j < 0) : frame x offset t j = false := by
  induction t generalizing j with
  | zero => exact blank _ (by omega)
  | succ t ih =>
    rw [update, ih j hj, ih (j-1) (by omega), ih (j-2) (by omega)]
    rfl

private theorem toggle_twice (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem cancel (a b c : Bool) (h : (a ^^ b) = (b ^^ c)) : a = c := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

/-- A toggle driven by a p-periodic signal returns after 2p ticks.
The difference between states p apart is invariant under every update. -/
theorem toggle_period (g drive : Nat → Bool) (p : Nat)
    (updateG : ∀ t, g (t+1) = (g t ^^ drive t))
    (periodic : ∀ t, drive (t+p) = drive t) (t : Nat) :
    g (t+p+p) = g t := by
  have delta (s : Nat) : (g (s+p) ^^ g s) = (g (0+p) ^^ g 0) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [show s+1+p = s+p+1 by omega, updateG (s+p), updateG s, periodic,
        toggle_twice, ih]
  exact cancel _ _ _ ((delta (t+p)).trans (delta t).symm)

/-- Once the entire right tail repeats at ticks s and s+p, every fixed
prefix repeats with at most n subsequent period doublings. -/
theorem repeat_from_tail (x : Row) (offset : Int) (s p : Nat)
    (tail : ∀ j, j < 0 → frame x offset (s+p) j = frame x offset s j)
    (n t : Nat) (j : Int) (hj : j < (n : Int)) :
    frame x offset (s+t+p*2^n) j = frame x offset (s+t) j := by
  induction n generalizing t j with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one]
    induction t generalizing j with
    | zero => exact tail j (by omega)
    | succ t prev =>
      rw [show s + (t+1) + p = s+t+p+1 by omega, ← Nat.add_assoc s t 1, update, update,
        prev j hj, prev (j-1) (by omega), prev (j-2) (by omega)]
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two, Nat.add_assoc s t, ← Nat.add_assoc t]
    apply toggle_period (fun u => frame x offset (s+u) j)
      (fun u => frame x offset (s+u) (j-1) || frame x offset (s+u) (j-2)) (p*2^n)
      (fun u => update x offset (s+u) j)
    intro u
    rw [← Nat.add_assoc, ih u (j-1) (by omega), ih u (j-2) (by omega)]

/-- For a seed blank to the right of offset, the prefix 0 ≤ j < n of the
moving frame has period dividing 2^n, with no transient. -/
theorem prefix_period (x : Row) (offset : Int) (blank : ∀ i, offset < i → x i = false)
    (n t : Nat) (j : Int) (hj : j < (n : Int)) :
    frame x offset (t + 2^n) j = frame x offset t j := by
  have tail (k : Int) (hk : k < 0) :
      frame x offset (0+1) k = frame x offset 0 k := by
    rw [ahead x offset blank _ k hk, ahead x offset blank 0 k hk]
  simpa using repeat_from_tail x offset 0 1 tail n t j hj

/-- The n sites immediately at and behind the moving front. -/
def frontWindow (x : Row) (offset : Int) (n t : Nat) : Fin n → Bool :=
  fun j => frame x offset t j.val

private theorem bound_hits {α : Type} (f : Nat → α) (test : α → Prop)
    (s p bound : Nat) (pos : 0 < p) (h : s+p ≤ bound)
    (rep : ∀ t, f (s+t+p) = f (s+t)) :
    (∃ t, test (f t)) ↔ (∃ t, t < bound ∧ test (f t)) := by
  constructor
  · rintro ⟨t, fired⟩
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases small : t < bound
      · exact ⟨t, small, fired⟩
      apply ih (s+(t-p-s)) (by omega)
      rw [← rep, show s+(t-p-s)+p = t by omega]
      exact fired
  · rintro ⟨t, _, fired⟩
    exact ⟨t, fired⟩

/-- Even an arbitrary test on the entire fixed-depth prefix can fire only
if it already fires in the first 2^n ticks, counting tick 0. -/
theorem prefix_hit_iff (x : Row) (offset : Int) (blank : ∀ i, offset < i → x i = false)
    (n : Nat) (test : (Fin n → Bool) → Prop) :
    (∃ t, test (frontWindow x offset n t)) ↔ (∃ t, t < 2^n ∧ test (frontWindow x offset n t)) := by
  apply bound_hits _ _ 0 (2^n) _ (Nat.pow_pos (by decide)) (by omega)
  intro t
  funext j
  exact prefix_period x offset blank n (0+t) j.val (by omega)

-- Finite pigeonhole principle specialized to binary windows, using Std only.
private theorem duplicate (m : Nat) (f : Nat → Nat) (bound : ∀ i, f i < m) :
    ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  induction m generalizing f with
  | zero => exact False.elim (Nat.not_lt_zero _ (bound 0))
  | succ m ih =>
    by_cases hit : ∃ i, i ≤ m ∧ f i = f (m+1)
    · obtain ⟨i, hi, eq⟩ := hit
      exact ⟨i, m+1, by omega, Nat.le_refl _, eq⟩
    have ne (i) (hi : i ≤ m) : f i ≠ f (m+1) := fun eq => hit ⟨i, hi, eq⟩
    -- Exclude the final value and compress m into the freed slot.
    let g (i : Nat) := if f (min i m) = m then f (m+1) else f (min i m)
    have bg (i) : g i < m := by
      have := ne (min i m) (Nat.min_le_right ..)
      have := bound (min i m)
      have := bound (m+1)
      unfold g
      split <;> omega
    obtain ⟨i, j, hij, hj, eq⟩ := ih g bg
    refine ⟨i, j, hij, by omega, ?_⟩
    unfold g at eq
    rw [Nat.min_eq_left (by omega : i ≤ m), Nat.min_eq_left hj] at eq
    have := ne i (by omega)
    have := ne j hj
    split at eq <;> split at eq <;> omega

private def pack (a : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * pack a n + (a n).toNat

private theorem pack_bound (a : Nat → Bool) (n : Nat) : pack a n < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Nat.pow_succ]
    cases a n <;> simp [Bool.toNat] <;> omega

private theorem pack_eq (a b : Nat → Bool) (n : Nat) (eq : pack a n = pack b n)
    (k : Nat) (hk : k < n) : a k = b k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack, pack] at eq
    by_cases last : k = n
    · subst k
      cases ha : a n <;> cases hb : b n <;> simp [ha, hb, Bool.toNat] at eq ⊢ <;> omega
    apply ih _ (by omega)
    cases ha : a n <;> cases hb : b n <;> simp [ha, hb, Bool.toNat] at eq <;> omega

/-- A spatial period on the right half-line implies a temporal repetition
in that half of the moving frame, since it has at most 2^q states. -/
theorem periodic_tail_repeat (x : Row) (offset : Int) (q : Nat) (pos : 0 < q)
    (periodic : ∀ i, offset < i → x (i+q) = x i) :
    ∃ s p : Nat, 0 < p ∧ s+p ≤ 2^q ∧
      ∀ j, j < 0 → frame x offset (s+p) j = frame x offset s j := by
  have spatial (t : Nat) (j : Int) (hj : j < 0) :
      frame x offset t (j-q) = frame x offset t j := by
    induction t generalizing j with
    | zero =>
      unfold frame
      rw [run, show offset + (↑(0:Nat) : Int) - (j-q) =
        offset + (↑(0:Nat) : Int) - j + q by omega, periodic _ (by omega)]
    | succ t prev =>
      rw [update, update, show j-q-1 = j-1-q by omega, show j-q-2 = j-2-q by omega,
        prev j hj, prev (j-1) (by omega), prev (j-2) (by omega)]
  let bit (t k : Nat) := frame x offset t (-1-k)
  obtain ⟨s, u, hsu, hu, eq⟩ :=
    duplicate (2^q) (fun t => pack (bit t) q) (fun t => pack_bound (bit t) q)
  refine ⟨s, u-s, by omega, by omega, ?_⟩
  rw [Nat.add_sub_of_le (by omega : s ≤ u)]
  have same (k : Nat) : bit u k = bit s k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases h : k < q
      · exact pack_eq (bit u) (bit s) q eq.symm k h
      have prev := ih (k-q) (by omega)
      unfold bit at prev ⊢
      rw [show -1-(k : Int) = -1-((k-q : Nat) : Int)-q by omega,
        spatial u _ (by omega), spatial s _ (by omega), prev]
  intro j hj
  have h := same (-1-j).toNat
  unfold bit at h
  rwa [show -1 - ((-1-j).toNat : Int) = j by omega] at h

/-- For any spatially periodic right tail, a detector at fixed depth in
the moving frame has finite-horizon reachability. This does not constrain a
stationary laboratory detector, whose depth behind the front grows with time. -/
theorem periodic_prefix_hit_iff (x : Row) (offset : Int) (q : Nat) (pos : 0 < q)
    (periodic : ∀ i, offset < i → x (i+q) = x i)
    (n : Nat) (test : (Fin n → Bool) → Prop) :
    (∃ t, test (frontWindow x offset n t)) ↔
    (∃ t, t < 2^(q+n) ∧ test (frontWindow x offset n t)) := by
  obtain ⟨s, p, positive, bound, tail⟩ := periodic_tail_repeat x offset q pos periodic
  have pow : 0 < (2 : Nat)^n := Nat.pow_pos (by decide)
  apply bound_hits _ _ s (p*2^n) _ (Nat.mul_pos positive pow)
  · rw [Nat.pow_add]
    have h := Nat.mul_le_mul_right (2^n) bound
    rw [Nat.add_mul] at h
    have h' := Nat.mul_le_mul_left s (show 1 ≤ 2^n by omega)
    rw [Nat.mul_one] at h'
    omega
  · intro t
    funext j
    exact repeat_from_tail x offset s p tail n t j.val (by omega)

end Rule30.Cascade
