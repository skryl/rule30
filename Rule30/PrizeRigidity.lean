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

theorem change_parity (x : Row) (i : Int) (n : Nat) :
    changes x i n % 2 = (x i ^^ run x n i).toNat := by
  induction n with
  | zero =>
    simp [changes, tally, run]
  | succ n ih =>
    rw [changes_next, Nat.add_mod, ih, change]
    cases x i <;> cases run x n i <;> cases run x (n+1) i <;> decide

/-- An odd number of changes starts and ends in different runs, so
either the initial budget is at most five or at least four units remain. -/
def rightMax (m : Nat) := 5*m + if m%2=0 then 9 else 5

theorem right_parity (x : Row) (i : Int) (n : Nat) :
    changes x (i+1) n ≤ rightMax (changes x i n) := by
  have pay : changes x (i+1) n + budget x i n ≤ 5 * changes x i n + budget x i 0 := by
    induction n with
    | zero => simp [changes, tally]
    | succ n ih =>
      have := right_step x i n
      rw [changes_next, changes_next]
      omega
  have start : budget x i 0 ≤ if x i then 9 else 5 := by
    simp only [budget, age, run]
    cases x i <;> cases x (i+1) <;> decide
  have finish : (if run x n i then 0 else 4) ≤ budget x i n := by
    rw [budget]
    split <;> omega
  rw [rightMax, change_parity]
  cases a : x i <;> cases b : run x n i <;>
    rw [a] at start <;> rw [b] at finish <;> simp at start finish ⊢ <;> omega

/-- Variation propagates to the right, uniformly over the unknown exterior. -/
theorem right (x : Row) (i : Int) (n : Nat) :
    changes x (i+1) n ≤ 5 * changes x i n + 9 := by
  apply Nat.le_trans (right_parity x i n)
  rw [rightMax]
  split <;> omega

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

/-! A joint estimate for growing windows. The two observations
(center, center OR right) distinguish the three stationary phases.
The pinning law propagates these phases in time linear in the radius. -/

private def phase (y : Row) (i : Int) : Bool × Bool := (y i, y i || y (i+1))

private def switched (x : Row) (i : Int) (t : Nat) :=
  decide (phase (run x t) i ≠ phase (run x (t+1)) i)

private def credit (y : Row) (i : Int) := (y i).toNat + 2 * (!y i && y (i+1)).toNat

private theorem switches_bound (x : Row) (i : Int) (n : Nat) :
    2 * tally (switched x i) n ≤ 3 * changes x i n + 2 := by
  have stronger :
      2 * tally (switched x i) n ≤ 3 * changes x i n + credit (run x n) i := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have le : 2 * (switched x i n).toNat + credit (run x n) i ≤
          3 * (change x i n).toNat + credit (run x (n+1)) i := by
        simp only [switched, phase, change, credit, run, step, Int.add_sub_cancel,
          show i+1+1 = i+2 by omega]
        cases run x n (i-1) <;> cases run x n i <;> cases run x n (i+1) <;>
          cases run x n (i+2) <;> decide
      rw [tally, changes_next]
      omega
  have small : credit (run x n) i ≤ 2 := by
    unfold credit
    cases run x n i <;> cases run x n (i+1) <;> decide
  omega

private def mirror (p : Bool × Bool) := (p.1 ^^ p.2, p.2)

private theorem reflect_phase (y : Row) (i : Int) (still : step y i = y i) :
    phase y (i-1) = mirror (phase y i) := by
  simp only [phase, step, mirror, Int.sub_add_cancel] at *
  revert still
  cases y (i-1) <;> cases y i <;> cases y (i+1) <;> decide

private theorem west (x : Row) (i : Int) (t d : Nat) (p : Bool × Bool)
    (h : ∀ k ≤ d, phase (run x (t+k)) i = p) :
    phase (run x t) (i-d) = (if d%2 = 0 then p else mirror p) := by
  induction d generalizing i p with
  | zero => simpa using h 0 (by omega)
  | succ d ih =>
    have prev (k : Nat) (hk : k ≤ d) : phase (run x (t+k)) (i-1) = mirror p := by
      have eq := congrArg Prod.fst ((h (k+1) (by omega)).trans (h k (by omega)).symm)
      rw [← Nat.add_assoc, run] at eq
      rw [reflect_phase _ _ eq, h k (by omega)]
    rw [show i-↑(d+1) = i-1-d by omega, ih _ _ prev]
    have twice : mirror (mirror p) = p := by
      rcases p with ⟨a,b⟩
      cases a <;> cases b <;> decide
    by_cases z : d%2 = 0
    · simp [z, show (d+1)%2 ≠ 0 by omega]
    · simp [z, show (d+1)%2 = 0 by omega, twice]

private theorem blank_east (x : Row) (i : Int) (t d : Nat)
    (h : ∀ k ≤ d, phase (run x (t+k)) i = (false, false)) :
    run x t (i+d) = false := by
  induction d generalizing i with
  | zero => simpa [phase] using congrArg Prod.fst (h 0 (by omega))
  | succ d ih =>
    rw [show i+↑(d+1) = i+1+d by omega]
    apply ih
    intro k hk
    have a := h k (by omega)
    have b := h (k+1) (by omega)
    rw [← Nat.add_assoc, run] at b
    simp only [phase, step, Int.add_sub_cancel] at *
    revert a b
    cases run x (t+k) (i-1) <;> cases run x (t+k) i <;> cases run x (t+k) (i+1) <;>
      cases run x (t+k) (i+1+1) <;> decide

/-- Waiting time supplied by the faster five-pair pinning lemma. -/
def waitTicks (r : Nat) := 9 * ((r+2)/2) - ((r+2)/2)/5

private theorem pin_east (x : Row) (i : Int) (r t d : Nat)
    (late : waitTicks r ≤ t) (pos : 0 < d) (near : d ≤ r+1)
    (pulse : ∀ u, t ≤ u + waitTicks r → u ≤ t → run x u i = true) :
    run x t (i+d) = decide (d%2 = 0) := by
  let k := (d+1)/2
  have p := Center.moving_pin_fast (n:=k) (x:=run x (t-waitTicks r))
    (i:=i) (h:=waitTicks r) (by
      intro j hj
      rw [← run_add]
      exact pulse _ (by omega) (by omega))
    (waitTicks r) d (by unfold k; omega) (by unfold k; omega)
    (by unfold k waitTicks; omega) (by omega)
  rw [← run_add, Nat.sub_add_cancel late] at p
  rw [p]
  by_cases even : d%2 = 0
  · rw [decide_eq_true even, decide_eq_true (show d = 2*k by unfold k; omega)]
  · rw [decide_eq_false even, decide_eq_false (show d ≠ 2*k by unfold k; omega)]

private theorem stable (x : Row) (i : Int) (t r : Nat) (late : waitTicks r ≤ t)
    (quiet : ∀ u, t ≤ u+waitTicks r → u ≤ t+r → switched x i u = false)
    (v : Nat) (lo : t ≤ v+waitTicks r) (hi : v ≤ t+r+1) :
    phase (run x v) i = phase (run x t) i := by
  have same (w : Nat) (hw : t-waitTicks r ≤ w) (hw' : w ≤ t+r+1) :
      phase (run x w) i = phase (run x (t-waitTicks r)) i := by
    induction w with
    | zero => rw [show t-waitTicks r = 0 by omega]
    | succ w ih =>
      by_cases eq : t-waitTicks r = w+1
      · rw [eq]
      have step := quiet w (by omega) (by omega)
      simp only [switched, decide_eq_false_iff_not, ne_eq, Classical.not_not] at step
      exact step.symm.trans (ih (by omega) (by omega))
  exact (same v (by omega) hi).trans (same t (by omega) (by omega)).symm

private theorem east (x : Row) (i : Int) (t r d : Nat) (late : waitTicks r ≤ t)
    (quiet : ∀ u, t ≤ u+waitTicks r → u ≤ t+r → switched x i u = false)
    (near : d ≤ r+1) :
    run x t (i+d) = (if d%2 = 0 then run x t i else !run x t i && run x t (i+1)) := by
  have same := stable x i t r late quiet
  by_cases here : d = 0
  · simp [here]
  cases c : run x t i with
  | true =>
    have on_ (u : Nat) (lo : t ≤ u + waitTicks r) (hi : u ≤ t) : run x u i = true :=
      (congrArg Prod.fst (same u lo (by omega))).trans c
    rw [pin_east _ _ _ _ _ late (by omega) near on_]
    by_cases z : d%2 = 0 <;> simp [z]
  | false =>
    cases b : run x t (i+1) with
    | false =>
      have clear (k : Nat) (hk : k ≤ d) : phase (run x (t+k)) i = (false,false) := by
        rw [same _ (by omega) (by omega), phase, c, b]
        rfl
      rw [blank_east _ _ _ _ clear]
      simp
    | true =>
      by_cases one : d = 1
      · simp [one, b]
      have on_ (u : Nat) (lo : t ≤ u + waitTicks r) (hi : u ≤ t) : run x u (i+1) = true := by
        have h := same u lo (by omega)
        simp [phase, c, b] at h
        simpa [h.1] using h.2
      rw [show i+(d : Int) = i+1+↑(d-1) by omega,
          pin_east _ _ _ _ _ late (by omega) (by omega) on_]
      by_cases z : d%2 = 0
      · simp [z, show (d-1)%2 ≠ 0 by omega]
      · simp [z, show (d-1)%2 = 0 by omega]

private theorem quiet_profile (x : Row) (i : Int) (t r : Nat) (late : waitTicks r ≤ t)
    (quiet : ∀ u, t ≤ u+waitTicks r → u ≤ t+r → switched x i u = false)
    (j : Int) (lo : i-r-1 ≤ j) (hi : j ≤ i+r+1) :
    run x t j = (if (j-i)%2 = 0 then run x t i else !run x t i && run x t (i+1)) := by
  by_cases side : i ≤ j
  · have e := east x i t r (j-i).toNat late quiet (by omega)
    rw [show i+↑(j-i).toNat = j by omega] at e
    simpa only [show ((j-i).toNat%2 = 0) = ((j-i)%2 = 0) by exact propext (by omega)] using e
  · have w := west x i t (i-j).toNat (phase (run x t) i) (by
      intro k hk
      exact stable x i t r late quiet _ (by omega) (by omega))
    rw [show i-↑(i-j).toNat = j by omega] at w
    have p := congrArg Prod.fst w
    by_cases z : (j-i)%2 = 0
    · simpa [phase, z, show (i-j).toNat%2 = 0 by omega] using p
    · simp only [if_neg z]
      rw [if_neg (show (i-j).toNat%2 ≠ 0 by omega)] at p
      simp only [mirror, phase] at p
      rw [p]
      cases run x t i <;> cases run x t (i+1) <;> decide

private theorem quiet_window (x : Row) (i : Int) (t r : Nat) (late : waitTicks r ≤ t)
    (quiet : ∀ u, t ≤ u+waitTicks r → u ≤ t+r → switched x i u = false) :
    abnormal (run x t) (i-r) (2*r) = false := by
  rw [all_faults]
  intro k hk
  have shape := quiet_profile x i t r late quiet
  let j := i-r+k
  change fault (run x t) j = false
  rw [fault, shape (j-1) (by unfold j; omega) (by unfold j; omega),
      shape (j+1) (by unfold j; omega) (by unfold j; omega),
      shape j (by unfold j; omega) (by unfold j; omega)]
  by_cases even : (j-i)%2 = 0
  · rw [if_pos even, if_neg (show (j-1-i)%2 ≠ 0 by omega),
        if_neg (show (j+1-i)%2 ≠ 0 by omega)]
    cases run x t i <;> cases run x t (i+1) <;> decide
  · rw [if_neg even, if_pos (show (j-1-i)%2 = 0 by omega),
        if_pos (show (j+1-i)%2 = 0 by omega)]
    cases run x t i <;> cases run x t (i+1) <;> decide

private theorem tally_add (f : Nat → Bool) (a b : Nat) :
    tally f (a+b) = tally f a + tally (fun k => f (a+k)) b := by
  induction b with
  | zero => simp [tally]
  | succ b ih => rw [← Nat.add_assoc, tally, ih, tally, Nat.add_assoc]

private theorem tally_le (f : Nat → Bool) (n : Nat) : tally f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (bit_le _)

private theorem slice_le (f : Nat → Bool) (a b n : Nat) (fit : a+b ≤ n) :
    tally (fun k => f (a+k)) b ≤ tally f n := by
  rw [← Nat.add_sub_of_le fit, tally_add, tally_add]
  omega

private theorem tally_or (f g : Nat → Bool) (n : Nat) :
    tally (fun t => f t || g t) n ≤ tally f n + tally g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [tally]
    cases f n <;> cases g n <;> simp only [Bool.toNat_false, Bool.toNat_true,
      Bool.false_or, Bool.true_or] <;> omega

private def hit (g : Nat → Bool) (t : Nat) : Nat → Bool
  | 0 => false
  | w+1 => hit g t w || g (t+w)

private theorem hit_zero (g : Nat → Bool) (t w : Nat) (h : hit g t w = false) :
    ∀ j < w, g (t+j) = false := by
  induction w with
  | zero => intro j hj; omega
  | succ w ih =>
    rw [hit, Bool.or_eq_false_iff] at h
    intro j hj
    by_cases eq : j = w
    · rw [eq]; exact h.2
    exact ih h.1 _ (by omega)

private theorem hit_sum (g : Nat → Bool) (m w n : Nat) (fit : m+w ≤ n+1) :
    tally (fun t => hit g t w) m ≤ w * tally g n := by
  induction w with
  | zero =>
    have eq : tally (fun _ => false) m = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [tally, ih (by omega)]; rfl
    simp only [hit, eq, Nat.zero_mul, Nat.le_refl]
  | succ w ih =>
    have a := ih (by omega)
    have b := slice_le g w m n (by omega)
    have c := tally_or (fun t => hit g t w) (fun t => g (w+t)) m
    simp only [hit, Nat.add_comm _ w, Nat.succ_mul]
    omega

private theorem charge_window (f g : Nat → Bool) (a b n : Nat)
    (clear : ∀ t, a ≤ t → (∀ u, t ≤ u+a → u ≤ t+b → g u = false) → f t = false) :
    tally f n ≤ a+b + (a+b+1) * tally g n := by
  by_cases short : n ≤ a+b
  · exact Nat.le_trans (tally_le _ _) (by omega)
  let m := n-a-b
  let w := a+b+1
  have middle (k : Nat) : tally (fun t => f (a+t)) k ≤ tally (fun t => hit g t w) k := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      apply Nat.add_le_add ih
      change (f (a+k)).toNat ≤ (hit g k w).toNat
      cases h : hit g k w with
      | true => exact bit_le _
      | false =>
        have silent : f (a+k) = false := by
          apply clear _ (by omega)
          intro u lo hi
          have u0 := hit_zero _ _ _ h (u-k) (by unfold w; omega)
          rwa [Nat.add_sub_of_le (show k ≤ u by omega)] at u0
        rw [silent]
        exact Nat.le_refl _
  have covered := Nat.le_trans (middle m) (hit_sum g m w n (by unfold m w; omega))
  have ends := tally_le f a
  have tail := tally_le (fun k => f (a+m+k)) b
  have eq : tally f n = tally f (a+m+b) := by rw [show a+m+b = n by unfold m; omega]
  rw [tally_add, tally_add] at eq
  unfold w at covered
  omega

/-- A joint estimate for a strip of 2r+3 sites centered at i. Each
change of phase can affect at most waitTicks r + r + 1 observations. -/
theorem linear_exceptions (x : Row) (i : Int) (r n : Nat) :
    2 * exceptions x (i-r) (2*r) n ≤ (waitTicks r+r+1) * (3 * changes x i n + 4) := by
  have raw := charge_window (fun t => abnormal (run x t) (i-r) (2*r)) (switched x i)
    (waitTicks r) r n (fun t => quiet_window x i t r)
  have paid := Nat.mul_le_mul_left (waitTicks r+r+1) (switches_bound x i n)
  rw [Nat.mul_left_comm _ 2, Nat.mul_add, Nat.mul_comm _ 2] at paid
  rw [Nat.mul_add, Nat.mul_comm _ 4]
  unfold exceptions
  omega

/-- Explicitly linear in the radius, even if the radius depends on n. -/
theorem linear_weight (x : Row) (i : Int) (v : Bool) (r n : Nat) :
    10 * exceptions x (i-r) (2*r) n ≤
      (27*r+53) * (6 * Center.weight x i v 0 n + 7) := by
  have a := Nat.mul_le_mul_left 5 (linear_exceptions x i r n)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at a
  apply Nat.le_trans a
  exact Nat.mul_le_mul (by unfold waitTicks; omega)
    (by have := changes_weight x i v n; omega)

end Rule30.Prize.Rigidity
