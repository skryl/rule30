import Rule30.CenterWeight

/-!
Frequency constraints from the nine-tick reset. A column with few
temporal changes forces both neighbors to change infrequently. Iterating
this observation gives a restriction on sparse colors in the center.
All three local stationary patterns occur in the statement, since an
absence of changes does not force a particular spatial phase.
-/

namespace Rule30.Prize.Rigidity

def tally (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => tally f n + (f n).toNat

def change (x : Row) (i : Int) (t : Nat) := run x t i ^^ run x (t+1) i

/-- Number of changes in the n updates from time 0 through time n. -/
def changes (x : Row) (i : Int) := tally (change x i)

theorem changes_next (x : Row) (i : Int) (t : Nat) :
    changes x i (t+1) = changes x i t + (change x i t).toNat := by rfl

private theorem bit_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

/-! The right neighbor. During a run of zeros it can only increase.
During a run of ones it can change only in the first nine updates. -/

/-- Number of high ticks immediately preceding t. -/
private def age (x : Row) (i : Int) : Nat → Nat
  | 0 => 0
  | t+1 => if run x t i then age x i t + 1 else 0

private theorem age_le (x : Row) (i : Int) (t : Nat) : age x i t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => rw [age]; split <;> omega

private theorem age_high (x : Row) (i : Int) (t d : Nat) (pos : 0 < d)
    (le : d ≤ age x i t) : run x (t-d) i = true := by
  induction t generalizing d with
  | zero => rw [age] at le; omega
  | succ t ih =>
    rw [age] at le
    split at le
    · rename_i on_
      by_cases single : d = 1
      · simpa [single] using on_
      · rw [show t+1-d = t-(d-1) by omega]
        exact ih _ (by omega) (by omega)
    · omega

private theorem settled (x : Row) (i : Int) (t : Nat) (high : run x t i = true)
    (long : 9 ≤ age x i t) : change x (i+1) t = false := by
  have ht := age_le x i t
  have pair := Center.reset (x:=x) (i:=i) (t-9) (by
    intro k hk
    rw [show t-9+k = t-(9-k) by omega]
    exact age_high x i _ _ (by omega) (by omega))
  rw [Nat.sub_add_cancel (by omega)] at pair
  rw [change, run, step, Int.add_sub_cancel, show i+1+1 = i+2 by omega,
      high, pair.1, pair.2]
  rfl

/-- The offset 4 in a low run spreads the cost of a high run over
its two boundaries. Switching either way adds at most five units. -/
private def budget (x : Row) (i : Int) (t : Nat) :=
  if run x t i then 9 - age x i t else 4 + (!run x t (i+1)).toNat

private theorem right_step (x : Row) (i : Int) (t : Nat) :
    (change x (i+1) t).toNat + budget x i (t+1) ≤
      budget x i t + 5 * (change x i t).toNat := by
  have cost := bit_le (change x (i+1) t)
  cases h : run x t i with
  | false =>
    have next : run x (t+1) (i+1) = (run x t (i+1) || run x t (i+2)) := by
      rw [run, step, Int.add_sub_cancel, show i+1+1 = i+2 by omega, h]
      simp [localRule]
    simp only [change, budget, age, h, next, Bool.false_eq_true, ↓reduceIte]
    cases run x (t+1) i <;> cases run x t (i+1) <;> cases run x t (i+2) <;> decide
  | true =>
    have spent : (change x (i+1) t).toNat ≤ 9 - age x i t := by
      by_cases old : 9 ≤ age x i t
      · rw [settled x i t h old, Bool.toNat_false]
        omega
      · omega
    rw [budget, budget, show change x i t = (run x t i ^^ run x (t+1) i) by rfl, age, h]
    have := bit_le (!run x (t+1) (i+1))
    cases run x (t+1) i <;> simp <;> omega

/-- Variation propagates to the right, uniformly over the unknown exterior. -/
theorem right (x : Row) (i : Int) (n : Nat) :
    changes x (i+1) n ≤ 5 * changes x i n + 9 := by
  suffices changes x (i+1) n + budget x i n ≤ 5 * changes x i n + 9 by omega
  induction n with
  | zero =>
    simp only [changes, tally, budget, age]
    cases run x 0 i <;> cases run x 0 (i+1) <;> decide
  | succ n ih =>
    have := right_step x i n
    rw [changes_next, changes_next]
    omega

/-! The left neighbor. An input OR can fall only if the center falls.
The extra term counts a high OR while the center is low. -/

private def extra (x : Row) (i : Int) (t : Nat) := !run x t i && run x t (i+1)

private theorem left_step (x : Row) (i : Int) (t : Nat) :
    (change x (i-1) t).toNat + (extra x i t).toNat ≤
    (change x i t).toNat + (change x i (t+1)).toNat + (extra x i (t+1)).toNat := by
  have table (l c r s m : Bool) :
      let u := localRule l c r
      let v := localRule c r s
      (l ^^ m).toNat + (!c && r).toNat ≤
        (c ^^ u).toNat + (u ^^ localRule m u v).toNat + (!u && v).toNat := by
    decide +revert +kernel
  have le := table (run x t (i-1)) (run x t i) (run x t (i+1)) (run x t (i+2))
    (run x (t+1) (i-1))
  simpa only [change, extra, run, step, Int.add_sub_cancel,
    show i+1+1 = i+2 by omega] using le

theorem left (x : Row) (i : Int) (n : Nat) :
    changes x (i-1) n ≤ 2 * changes x i n + 2 := by
  have stronger : changes x (i-1) n ≤
      changes x i n + changes x i (n+1) + (extra x i n).toNat := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := left_step x i n
      rw [changes_next, changes_next x i (n+1), changes_next x i n] at *
      omega
  have a := bit_le (extra x i n)
  have b := bit_le (change x i n)
  rw [changes_next] at stronger
  omega

theorem distant (x : Row) (i j : Int) (n : Nat) :
    changes x j n + 3 ≤ 5^(j-i).natAbs * (changes x i n + 3) := by
  suffices ∀ d : Nat, (j-i).natAbs = d →
      changes x j n + 3 ≤ 5^d * (changes x i n + 3) from this _ rfl
  intro d
  induction d generalizing j with
  | zero =>
    intro h
    rw [show j = i by omega, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl _
  | succ d ih =>
    intro h
    rw [Nat.pow_succ, Nat.mul_comm (5^d), Nat.mul_assoc]
    by_cases side : j < i
    · have a := ih (j+1) (by omega)
      have b := left x (j+1) n
      rw [Int.add_sub_cancel] at b
      omega
    · have a := ih (j-1) (by omega)
      have b := right x (j-1) n
      rw [Int.sub_add_cancel] at b
      omega

/-- Count the two possible ends of each change, allowing for tick n. -/
theorem changes_weight (x : Row) (i : Int) (v : Bool) (n : Nat) :
    changes x i n ≤ 2 * Center.weight x i v 0 n + 1 := by
  let mark := fun t => (decide (run x t i = v)).toNat
  have h : changes x i n ≤ 2 * Center.weight x i v 0 n + mark n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have one : (change x i n).toNat ≤ mark n + mark (n+1) := by
        unfold change mark
        cases run x n i <;> cases run x (n+1) i <;> cases v <;> decide
      rw [changes_next, Center.weight, Nat.zero_add]
      unfold mark at *
      omega
  exact Nat.le_trans h (Nat.add_le_add_left (bit_le _) _)

/-! When sites i and i+1 hold still for one tick, the triple centered at
i must be 000, 010 or 101. Longer intervals obey the same two-step law. -/

private def fault (y : Row) (i : Int) :=
  (y (i-1) ^^ y (i+1)) || (y i && y (i+1))

/-- A spatial test on the r+3 sites from i-1 through i+r+1. -/
def abnormal (y : Row) (i : Int) : Nat → Bool
  | 0 => fault y i
  | r+1 => fault y i || abnormal y (i+1) r

private theorem local_fault (y : Row) (i : Int) :
    fault y i = false ↔ y (i-1) = y (i+1) ∧ (y (i-1) && y i) = false := by
  unfold fault
  cases y (i-1) <;> cases y i <;> cases y (i+1) <;> decide

private theorem all_faults (y : Row) (i : Int) (r : Nat) :
    abnormal y i r = false ↔ ∀ k : Nat, k ≤ r → fault y (i+k) = false := by
  induction r generalizing i with
  | zero => simp [abnormal]
  | succ r ih =>
    rw [abnormal, Bool.or_eq_false_iff, ih]
    constructor
    · rintro ⟨h,hs⟩ (_|k) hk
      · simpa using h
      · rw [show i+↑(k+1) = i+1+k by omega]
        exact hs k (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      intro k hk
      rw [show i+1+k = i+↑(k+1) by omega]
      exact h _ (by omega)

/-- Passing the spatial test means the word is the restriction of the
all-zero configuration or of one of the two alternating configurations. -/
theorem normal_iff (y : Row) (i : Int) (r : Nat) :
    abnormal y i r = false ↔
      (y (i-1) && y i) = false ∧
      ∀ k : Nat, k < r+3 → y (i-1+k) = (if k%2 = 0 then y (i-1) else y i) := by
  rw [all_faults]
  constructor
  · intro h
    have first := (local_fault y i).mp (by simpa using h 0 (by omega))
    refine ⟨first.2, ?_⟩
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases small : k < 2
      · rcases show k=0 ∨ k=1 by omega with rfl | rfl <;> simp
      have eq := ((local_fault ..).mp (h (k-2) (by omega))).1
      rw [show i-1+k = i+↑(k-2)+1 by omega, ← eq,
          show i+↑(k-2)-1 = i-1+↑(k-2) by omega, ih (k-2) (by omega) (by omega),
          show (k-2)%2 = k%2 by omega]
  · rintro ⟨off, pat⟩ k hk
    rw [local_fault, show i+k-1 = i-1+k by omega,
        show i+k+1 = i-1+↑(k+2) by omega, show i+k = i-1+↑(k+1) by omega,
        pat k (by omega), pat (k+1) (by omega), pat (k+2) (by omega)]
    by_cases e : k%2 = 0
    · simp [e, show (k+2)%2 = 0 by omega, show (k+1)%2 ≠ 0 by omega, off]
    · simp [e, show (k+2)%2 ≠ 0 by omega, show (k+1)%2 = 0 by omega,
        Bool.and_comm (y i), off]

private theorem charge (x : Row) (i : Int) (t : Nat) :
    (change x i t).toNat ≤ (fault (run x t) i).toNat ∧
      (fault (run x t) i).toNat ≤ (change x i t).toNat + (change x (i+1) t).toNat := by
  simp only [change, fault, run, step, Int.add_sub_cancel, show i+1+1 = i+2 by omega]
  cases run x t (i-1) <;> cases run x t i <;> cases run x t (i+1) <;>
    cases run x t (i+2) <;> decide

/-- Count times in [0,n) with a window outside the three stationary patterns. -/
def exceptions (x : Row) (i : Int) (r : Nat) :=
  tally fun t => abnormal (run x t) i r

private theorem fault_le (y : Row) (i : Int) (r : Nat) :
    (fault y i).toNat ≤ (abnormal y i r).toNat := by
  cases r with
  | zero => exact Nat.le_refl _
  | succ r =>
    rw [abnormal]
    cases fault y i <;> cases abnormal y (i+1) r <;> decide

theorem changes_exceptions (x : Row) (i : Int) (r n : Nat) :
    changes x i n ≤ exceptions x i r n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add ih (Nat.le_trans (charge x i n).1 (fault_le _ _ r))

private theorem exceptions_next (x : Row) (i : Int) (r n : Nat) :
    exceptions x i (r+1) n ≤ changes x i n + exceptions x (i+1) r n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have c := (charge x i n).2
    have d := (charge x (i+1) n).1
    have f := fault_le (run x n) (i+1) r
    unfold exceptions at *
    rw [tally, changes_next, tally, abnormal]
    cases a : fault (run x n) i <;> cases b : abnormal (run x n) (i+1) r <;>
      rw [a] at c <;> rw [b] at f <;>
      simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_or, Bool.true_or] at * <;> omega

/-- Sum of 5^j for j = 0 through r+1. -/
def factor : Nat → Nat
  | 0 => 6
  | r+1 => 1 + 5 * factor r

theorem exceptions_bound (x : Row) (i : Int) (r n : Nat) :
    exceptions x i r n ≤ factor r * (changes x i n + 3) := by
  induction r generalizing i with
  | zero =>
    have a : exceptions x i 0 n ≤ changes x i n + changes x (i+1) n := by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih =>
        have c := (charge x i n).2
        unfold exceptions at *
        rw [tally, abnormal, changes_next, changes_next]
        omega
    have b := right x i n
    rw [factor]
    omega
  | succ r ih =>
    have a := exceptions_next x i r n
    have b := ih (i+1)
    have c := right x i n
    have d := Nat.mul_le_mul_left (factor r)
      (show changes x (i+1) n + 3 ≤ 5 * (changes x i n + 3) by omega)
    rw [Nat.mul_left_comm (factor r) 5] at d
    rw [factor, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega

/-- Finite form, with no assumption about the existence of any density. -/
theorem exceptions_weight (x : Row) (i j : Int) (v : Bool) (r n : Nat) :
    exceptions x j r n ≤
      factor r * 5^(j-i).natAbs * (2 * Center.weight x i v 0 n + 4) := by
  rw [Nat.mul_assoc (factor r)]
  apply Nat.le_trans (exceptions_bound x j r n)
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (distant x i j n)
  exact Nat.mul_le_mul_left _ (by have := changes_weight x i v n; omega)

/-- The count f n among the first n observations has density zero. -/
def Sparse (f : Nat → Nat) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n ≥ N, k * f n ≤ n

private theorem Sparse.majorant {f g : Nat → Nat} (h : Sparse f) (a b : Nat)
    (le : ∀ n, g n ≤ a * f n + b) : Sparse g := by
  intro k
  obtain ⟨N, hn⟩ := h (2*(k*a))
  refine ⟨N + 2*(k*b), fun n late => ?_⟩
  have small := hn n (by omega)
  have upper := Nat.mul_le_mul_left k (le n)
  rw [Nat.mul_assoc 2] at small
  rw [Nat.mul_add, ← Nat.mul_assoc] at upper
  omega

/-- A vanishing change rate in one column is equivalent to every fixed
spatial window taking one of the three stationary forms with density one. -/
theorem sparse_changes_iff (x : Row) (i : Int) :
    Sparse (changes x i) ↔ ∀ j r, Sparse (exceptions x j r) := by
  constructor
  · intro h j r
    let c := factor r * 5^(j-i).natAbs
    apply h.majorant c (c*3)
    intro n
    rw [← Nat.mul_add, show c = factor r * 5^(j-i).natAbs by rfl, Nat.mul_assoc]
    exact Nat.le_trans (exceptions_bound x j r n) (Nat.mul_le_mul_left _ (distant x i j n))
  · intro h
    apply (h i 0).majorant 1 0
    intro n
    simpa using changes_exceptions x i 0 n

/-- In particular, if either center color in the prize problem has
density zero then every fixed spatial window is almost always stationary.
This conditional statement leaves non-extreme biases open. -/
theorem rare_center_color (v : Bool) (h : Sparse (Center.weight Counter.one 0 v 0)) :
    ∀ j r, Sparse (exceptions Counter.one j r) := by
  apply (sparse_changes_iff Counter.one 0).mp
  exact h.majorant 2 1 (changes_weight Counter.one 0 v)

end Rule30.Prize.Rigidity
