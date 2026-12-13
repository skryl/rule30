import Rule30.Plan.Planes

/-!
Bit-parallel computation in Lean's kernel. Use the same lane j at
each site, with L lanes per site. After a step, drop the outermost
site on either side of the cone. The observation is five sites wide.
-/
namespace Rule30.Plan.Packed
open Planes

def ones (n : Nat) : Nat := (1 <<< n) - 1

@[simp] theorem ones_bit (n i : Nat) : (ones n).testBit i = decide (i < n) := by
  simp [ones, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

def bit (L r i j : Nat) := r.testBit (L*i+j)

/-- Concatenate two strips after clipping the first to n sites. -/
def join (L n x y : Nat) := (x &&& ones (L*n)) ||| (y <<< (L*n))

variable {L j i n x y : Nat}

private theorem in_site (hj : j < L) (hi : i < n) : L*i+j < L*n := by
  have h := Nat.mul_le_mul_left L hi
  rw [Nat.mul_succ] at h
  omega

theorem join_left (hj : j < L) (hi : i < n) :
    bit L (join L n x y) i j = bit L x i j := by
  have lt := in_site hj hi
  simp [bit, join, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, lt, Nat.not_le.mpr lt]

theorem join_right (hi : n ≤ i) :
    bit L (join L n x y) i j = bit L y (i-n) j := by
  have h := Nat.mul_le_mul_left L hi
  have le : L*n ≤ L*i+j := by omega
  simp [bit, join, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, le, Nat.not_lt.mpr le,
    Nat.mul_sub, show L*i+j-L*n = L*i-L*n+j by omega]

def update (L r : Nat) := r ^^^ ((r >>> L) ||| (r >>> (2*L)))

theorem update_bit (r : Nat) :
    bit L (update L r) i j = localRule (bit L r i j) (bit L r (i+1) j) (bit L r (i+2) j) := by
  simp only [bit, update, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, localRule,
    Nat.mul_add, Nat.mul_one, Nat.mul_two]
  congr 3 <;> omega

def Tracks (L r j h : Nat) (x : Row) :=
  ∀ i < 2*h+5, bit L r i j = x (i-h)

theorem Tracks.step {x : Row} {h r : Nat} (tr : Tracks L r j (h+1) x) :
    Tracks L (update L r) j h (Rule30.step x) := by
  intro i hi
  rw [update_bit, tr i (by omega), tr _ (by omega), tr _ (by omega)]
  unfold Rule30.step
  congr 2 <;> omega

/-- Record the center five sites at times 0 through h-1. -/
def record (L r : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => join L 5 (r >>> (L*(h+1))) (record L (update L r) h)

theorem record_bit {x : Row} {h r : Nat} (hj : j < L) (tr : Tracks L r j h x)
    (t k : Nat) (ht : t < h) (hk : k < 5) :
    bit L (record L r h) (5*t+k) j = run x t k := by
  induction t generalizing x h r with
  | zero =>
    cases h with
    | zero => omega
    | succ h =>
      rw [record, Nat.mul_zero, Nat.zero_add, join_left hj hk]
      have eq := tr (h+1+k) (by omega)
      rw [show (↑(h+1+k) : Int) - ↑(h+1) = k by omega] at eq
      simpa [run, bit, Nat.testBit_shiftRight, Nat.mul_add, Nat.add_assoc] using eq
  | succ t ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [record, join_right (by omega), show 5*(t+1)+k-5 = 5*t+k by omega,
        ih tr.step (by omega), show t+1 = 1+t by omega, run_add]
      rfl

/-- Keep the low lane of each matching five-site group. Only bits at
offsets 5*L*t + j are used. -/
def matchesAt (L history p : Nat) : Nat → Nat
  | 0 => ones (L*(5*512))
  | k+1 =>
    let a := history >>> (L*k)
    (if p.testBit k then a else a ^^^ ones (L*(5*512))) &&& matchesAt L history p k

theorem matches_bit {r p t : Nat} (hj : j < L) (ht : t < 512)
    (h : bit L (matchesAt L r p n) (5*t) j = true) :
    ∀ k < n, bit L r (5*t+k) j = p.testBit k := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro k hk
    rw [matchesAt, bit, Nat.testBit_and, Bool.and_eq_true] at h
    by_cases eq : k = n
    · subst k
      have lt := in_site (i := 5*t) (n := 5*512) hj (by omega)
      have e : L*n + (L*(5*t)+j) = L*(5*t+n)+j := by rw [Nat.mul_add]; omega
      have a := h.1
      cases hx : p.testBit n <;>
        simp [hx, Nat.testBit_xor, Nat.testBit_shiftRight, lt, e, bit] at a ⊢ <;> exact a
    · exact ih h.2 k (by omega)

def foldTimes (L x : Nat) : Nat → Nat
  | 0 => x &&& ones L
  | d+1 => foldTimes L (x ||| (x >>> (L*(5*2^d)))) d

theorem fold_hit {d r : Nat} (h : (foldTimes L r d).testBit j = true) :
    ∃ t < 2^d, bit L r (5*t) j = true := by
  induction d generalizing r with
  | zero =>
    rw [foldTimes, Nat.testBit_and, Bool.and_eq_true] at h
    exact ⟨0, by decide, by simpa [bit] using h.1⟩
  | succ d ih =>
    rw [foldTimes] at h
    obtain ⟨t, ht, hit⟩ := ih h
    rw [bit, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at hit
    rw [Nat.pow_succ]
    rcases hit with hit | hit
    · exact ⟨t, by omega, hit⟩
    · refine ⟨2^d+t, by omega, ?_⟩
      simpa [bit, Nat.mul_add, Nat.add_assoc] using hit

def seen (L a p : Nat) := foldTimes L (matchesAt L a p 5) 9

def joint (L a b : Nat) : Nat → Nat
  | 0 => ones L
  | p+1 => (seen L a p ||| seen L b p) &&& joint L a b p

def coverage (L r s : Nat) := joint L (record L r 512) (record L s 512) 32

/-- Turn a finite binary string into the low bits of a number. -/
def pack (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => (if f n then 2^n else 0) ||| pack f n

theorem pack_bit (f : Nat → Bool) (n i : Nat) :
    (pack f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Nat.testBit_or, ih]
    by_cases eq : i = n
    · subst i
      cases e : f n <;> simp [e, Nat.testBit_two_pow]
    · have lt : i < n+1 ↔ i < n := by omega
      cases e : f n <;> simp [e, lt, Nat.testBit_two_pow, Ne.symm eq]

theorem pack_lt (f : Nat → Bool) (n : Nat) : pack f n < 2^n := by
  have h : pack f n % 2^n = pack f n := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Nat.testBit_mod_two_pow, pack_bit]
  rw [← h]
  exact Nat.mod_lt _ (by exact Nat.pow_pos (by decide))

private theorem joint_bit {a b : Nat} (hit : (joint L a b n).testBit j = true) {p : Nat}
    (hp : p < n) : (seen L a p).testBit j = true ∨ (seen L b p).testBit j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [joint, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at hit
    by_cases e : p = n
    · exact e.symm ▸ hit.1
    · exact ih hit.2 (by omega)

def Shows (x y : Row) := ∃ t < 512, slice (run x t) 0 5 = slice y 0 5

private theorem show_of_seen {r : Nat} {x y : Row} (hj : j < L) (tr : Tracks L r j 512 x)
    (hit : (seen L (record L r 512) (pack (fun k => y k) 5)).testBit j = true) :
    Shows x y := by
  obtain ⟨t, ht, h⟩ := fold_hit hit
  change t < 512 at ht
  refine ⟨t, ht, ?_⟩
  apply List.ext_getElem
  · simp
  intro k hk hk'
  rw [get_slice, get_slice, Int.zero_add]
  simp only [length_slice] at hk
  have e := matches_bit hj ht h k hk
  simpa [record_bit hj tr t k ht hk, pack_bit, hk] using e

/-- Every requested pattern occurs at this lane in one of the two rows. -/
theorem coverage_sound {x y : Row} {r s : Nat} (hj : j < L)
    (a : Tracks L r j 512 x) (b : Tracks L s j 512 y)
    (hit : (coverage L r s).testBit j = true) (z : Row) :
    Shows x z ∨ Shows y z := by
  rcases joint_bit hit (pack_lt (fun k => z k) 5) with h | h
  · exact Or.inl (show_of_seen hj a h)
  · exact Or.inr (show_of_seen hj b h)

end Rule30.Plan.Packed
