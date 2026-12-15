import Rule30.PrizeTap
import Rule30.PrizeHybrid

/-!
Adaptive bit queries on a k-bit index j. The stride d and offset a
in center(a+d*j) are fixed before choosing the tree. The cost is the
worst-case number of binary input probes. In particular a k-probe lower
bound is logarithmic in the size of the index domain.

Odd weight on a full cube forces depth k. Sliding the cube one stride
relates this test to a discrepancy between two center samples. The
second application uses the clock's control bit on a rightward path.
-/
namespace Rule30.PrizeQuery
open Counter PrizeLinear PrizeHybrid

variable {k n d a r w i j : Nat} {f g : Nat → Bool}

/-- An internal node chooses the next input bit to read.
The two subtrees may make different choices. -/
inductive Tree where
  | leaf (b : Bool)
  | ask (bit : Nat) (on off : Tree)

def Tree.eval : Tree → Nat → Bool
  | .leaf b, _ => b
  | .ask bit on off, x => if x.testBit bit then on.eval x else off.eval x

def Tree.depth : Tree → Nat
  | .leaf _ => 0
  | .ask _ on off => 1 + max on.depth off.depth

def Tree.Exact (t : Tree) (k : Nat) (f : Nat → Bool) :=
  ∀ x < 2^k, t.eval x = f x

def FullDepth (k : Nat) (f : Nat → Bool) :=
  ∀ t : Tree, t.Exact k f → k ≤ t.depth

private def lookup : Nat → Nat → (Nat → Bool) → Tree
  | 0, _, f => .leaf (f 0)
  | k+1, bit, f => .ask bit
      (lookup k (bit+1) (fun x => f (2*x+1))) (lookup k (bit+1) (fun x => f (2*x)))

private theorem lookup_depth (k bit : Nat) (f : Nat → Bool) :
    (lookup k bit f).depth = k := by
  induction k generalizing bit f with
  | zero => rfl
  | succ k ih => simp [lookup, Tree.depth, ih, Nat.add_comm]

private theorem lookup_correct (k bit : Nat) (f : Nat → Bool) (x : Nat)
    (small : x >>> bit < 2^k) : (lookup k bit f).eval x = f (x >>> bit) := by
  induction k generalizing bit f with
  | zero =>
    simp only [Nat.pow_zero] at small
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)]
    rfl
  | succ k ih =>
    have next : x >>> (bit+1) < 2^k := by
      rwa [Nat.shiftRight_succ, Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]
    have digit : x.testBit bit = decide ((x >>> bit)%2 = 1) := by
      rw [← Nat.testBit_zero, Nat.testBit_shiftRight, Nat.add_zero]
    rw [lookup, Tree.eval, digit]
    split
    · rename_i yes
      rw [ih _ _ next, Nat.shiftRight_succ]
      have := of_decide_eq_true yes
      congr 1
      omega
    · rename_i no
      rw [ih _ _ next, Nat.shiftRight_succ]
      have bad : (x >>> bit)%2 ≠ 1 := fun h => no (decide_eq_true h)
      congr 1
      omega

/-- Reading all k bits once always suffices for a finite table. -/
theorem upper (k : Nat) (f : Nat → Bool) : ∃ t : Tree, t.Exact k f ∧ t.depth = k := by
  refine ⟨lookup k 0 f, ?_, lookup_depth ..⟩
  intro x small
  simpa using lookup_correct k 0 f x (by simpa)

theorem Tree.degree (t : Tree) (k : Nat) : BitDegree k t.depth t.eval := by
  induction t with
  | leaf b => exact BitDegree.const k 0 b
  | ask bit on off left right =>
    exact (BitDegree.bit k bit).branch
      (left.mono (Nat.le_max_left _ off.depth)) (right.mono (Nat.le_max_right on.depth _))

theorem odd_depth (odd : RawCounter.parity f (2^k) = true) : FullDepth k f := by
  intro t exactOn
  exact odd_degree odd ((t.degree k).congr exactOn)

/-- With no offset or stride, all fifteen index bits are needed in
the worst case on the first 32768 single-seed center samples. -/
theorem center_depth : FullDepth 15 center := odd_depth odd_center

private theorem parity_congr (eq : ∀ x < n, f x = g x) :
    RawCounter.parity f n = RawCounter.parity g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RawCounter.parity, RawCounter.parity, ih (fun x h => eq _ (by omega)), eq n (by omega)]

/-- The XOR of all successive differences leaves just the endpoints. -/
theorem telescope (f : Nat → Bool) (n : Nat) :
    RawCounter.parity (fun j => f j ^^ f (j+1)) n = (f 0 ^^ f n) := by
  induction n with
  | zero => simp [RawCounter.parity]
  | succ n ih =>
    rw [RawCounter.parity, ih]
    exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) by decide) _ _ _

def progression (f : Nat → Bool) (a d x : Nat) := f (a+d*x)

theorem slide (f : Nat → Bool) (a d n : Nat) :
    (RawCounter.parity (progression f a d) n ^^ RawCounter.parity (progression f (a+d) d) n) =
      (f a ^^ f (a+d*n)) := by
  have shifted : progression f (a+d) d = fun j => progression f a d (j+1) := by
    funext j
    unfold progression
    rw [Nat.mul_succ, show a+d+d*j = a+(d*j+d) by omega]
  rw [shifted, RawCounter.parity_pair, telescope]
  simp [progression]

private theorem one_odd (ne : f a ≠ f (a+d*2^k)) :
    ∃ b, (b = a ∨ b = a+d) ∧ RawCounter.parity (progression f b d) (2^k) = true := by
  have h := slide f a d (2^k)
  cases v : RawCounter.parity (progression f a d) (2^k) with
  | true => exact ⟨a, Or.inl rfl, v⟩
  | false =>
    refine ⟨a+d, Or.inr rfl, ?_⟩
    rw [v, Bool.false_xor] at h
    rw [h]
    exact (show ∀ a b : Bool, a ≠ b → (a ^^ b) = true by decide) _ _ ne

/-- Restricting the stride to 1 would test only dyadic periods.
Varying it covers every possible eventual period. -/
theorem odd_iff :
    (∀ d : Nat, 0 < d → ∀ k T : Nat, ∃ a ≥ T,
      RawCounter.parity (progression center a d) (2^k) = true) ↔
    ¬ ∃ T p, 0 < p ∧ Center.Repeats one 0 T p := by
  constructor
  · rintro odd ⟨T,p,hp,rep⟩
    obtain ⟨a,late,h⟩ := odd p hp 1 T
    have eq : center (a+p) = center a := rep a late
    simp [RawCounter.parity, progression, eq] at h
  · intro none d pos k T
    have diff : ∃ a ≥ T, center a ≠ center (a+d*2^k) := by
      apply Classical.byContradiction
      intro all
      apply none
      refine ⟨T,d*2^k,Nat.mul_pos pos (Nat.pow_pos (by decide)), ?_⟩
      exact fun a ha => Classical.byContradiction fun ne => all ⟨a,ha,Ne.symm ne⟩
    obtain ⟨a,late,ne⟩ := diff
    obtain ⟨b,bounds,h⟩ := one_odd ne
    exact ⟨b,by omega,h⟩

/-- Every stride has arbitrarily late full-depth instances at every
scale exactly when the center is not eventually periodic. -/
theorem full_depth_iff :
    (∀ d : Nat, 0 < d → ∀ k T : Nat, ∃ a ≥ T,
      FullDepth k (progression center a d)) ↔
    ¬ ∃ T p, 0 < p ∧ Center.Repeats one 0 T p := by
  constructor
  · rintro hard ⟨T,p,hp,rep⟩
    obtain ⟨a,late,h⟩ := hard p hp 1 T
    have simple : (Tree.leaf (center a)).Exact 1 (progression center a p) := by
      intro x small
      rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
      · simp [Tree.eval,progression]
      · simpa [Tree.eval,progression,center] using (rep a late).symm
    exact Nat.not_succ_le_zero 0 (h _ simple)
  · intro none d pos k T
    obtain ⟨a,late,h⟩ := odd_iff.mpr none d pos k T
    exact ⟨a,late,odd_depth h⟩

/-- If the width-w block first appears at r, every stride and scale
fitting before r gives a full cube ending in [r-d,r+w). -/
theorem fresh_odd (first : Fresh f r w) (pos : 0 < d) (fits : d*2^k ≤ r) :
    ∃ a, r ≤ a+d*2^k ∧ a+d*(2^k-1) < r+w ∧
      RawCounter.parity (progression f a d) (2^k) = true := by
  have length := Nat.mul_pos pos (Nat.pow_pos (by decide : 0 < 2) (n := k))
  obtain ⟨z,hz,ne⟩ := first (r-d*2^k) (by omega)
  rw [show r+z = r-d*2^k+z+d*2^k by omega] at ne
  obtain ⟨b,bounds,h⟩ := one_odd ne
  have enough := Nat.mul_le_mul_left d (show 1 ≤ 2^k from Nat.pow_pos (by decide))
  rw [Nat.mul_one] at enough
  rw [Nat.mul_sub, Nat.mul_one]
  exact ⟨b,by omega,by omega,h⟩

/-- A finite range where the hard progressions are certified to exist.
Every queried time lies below 32768. -/
theorem center_progression (pos : 0 < d) (fits : d*2^k ≤ 32750) :
    ∃ a, 32750 ≤ a+d*2^k ∧ a+d*(2^k-1) < 32768 ∧
      FullDepth k (progression center a d) := by
  obtain ⟨a,low,high,odd⟩ := fresh_odd suffix_32768 pos fits
  exact ⟨a,low,high,odd_depth odd⟩

/-- The two bits in the difference have consecutive local indices j,
so they are two physical ticks apart in the center column. -/
def affine (i j : Nat) := center (tap i+2*j)

def diff (f : Nat → Bool) (s j : Nat) := f (s+j) ^^ f (s+j+1)

/-- The two derivatives XOR to the raw control cell of the tap.
All three quantities are measured on the single-seed orbit. -/
theorem control (late : ready i ≤ tap i+j) (x : Nat) :
    (diff (affine i) j x ^^ diff (Prize.Discrepancy.parity (tap i)) j x) =
    RawCounter.source i (tap i+j+x) := by
  have next := RawCounter.next i (tap i+j+x) (by omega)
  have target (t : Nat) : RawCounter.target i t = read t (tap i) := (read_eq _ _).symm
  rw [target, target] at next
  unfold diff affine center
  rw [← Prize.Discrepancy.center, ← Prize.Discrepancy.center,
    Prize.Discrepancy.anchored, Prize.Discrepancy.anchored,
    ← Nat.add_assoc, ← Nat.add_assoc (tap i) _ 1, ← Nat.add_assoc (tap i) j x, next]
  exact (show ∀ a b c d : Bool,
    (((a ^^ b) ^^ ((a ^^ d) ^^ c)) ^^ (b ^^ c)) = d by decide) _ _ _ _

theorem source_odd {s : Nat} (late : ready i ≤ s) :
    RawCounter.parity (fun x => RawCounter.source i (s+x)) (2^i) = true := by
  let f := fun x => read (s+x) (tap i)
  have eq (x : Nat) : RawCounter.source i (s+x) = (f x ^^ f (x+1)) := by
    have next := RawCounter.next i (s+x) (by omega)
    have target (t : Nat) : RawCounter.target i t = read t (tap i) := (read_eq _ _).symm
    rw [target, target] at next
    unfold f
    rw [← Nat.add_assoc, next]
    simp
  rw [parity_congr (fun x _ => eq x), telescope]
  unfold f
  rw [Nat.add_zero, flip i _ late]
  simp

/-- The raw control at every sufficiently late phase depends on all
i bits of the time offset in the worst case. -/
theorem source_depth {s : Nat} (late : ready i ≤ s) :
    FullDepth i (fun x => RawCounter.source i (s+x)) :=
  odd_depth (source_odd late)

/-- Across a complete half-cycle, exactly one derivative has odd weight. -/
theorem derivative_parity (late : ready i ≤ tap i+j) :
    (RawCounter.parity (diff (affine i) j) (2^i) ^^
      RawCounter.parity (diff (Prize.Discrepancy.parity (tap i)) j) (2^i)) = true := by
  rw [RawCounter.parity_pair, parity_congr (fun x _ => control late x)]
  exact source_odd late

/-- The late derivatives, as functions of the *local input* x < 2^i,
cannot both be evaluated by trees shallower than i. -/
theorem derivative_depth (late : ready i ≤ tap i+j) :
    FullDepth i (diff (affine i) j) ∨
    FullDepth i (diff (Prize.Discrepancy.parity (tap i)) j) := by
  have h := derivative_parity late
  cases v : RawCounter.parity (diff (affine i) j) (2^i) with
  | true => exact Or.inl (odd_depth v)
  | false =>
    rw [v,Bool.false_xor] at h
    exact Or.inr (odd_depth h)

/-- A proposed period forces full query depth on the path derivative
sampled with stride equal to the odd part of that period. -/
theorem periodic_correction {T h z : Nat}
    (rep : Center.Repeats one 0 T ((2*z+1)*2^h)) (hi : h ≤ i+1)
    (late : T+ready i ≤ j) :
    FullDepth i (diff (progression (Prize.Discrepancy.parity (tap i)) j (2*z+1)) 0) := by
  apply odd_depth
  unfold diff
  simp only [Nat.zero_add]
  rw [telescope]
  simp [progression, PrizeTap.parity_flip rep hi j late]

end Rule30.PrizeQuery
