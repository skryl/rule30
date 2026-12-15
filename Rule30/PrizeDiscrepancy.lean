import Rule30.Counter

/-!
Problem 2 of the Rule 30 prize. Track the two clocks at the left edge
of the single-site seed to the *fixed* center. Every step of the path
XORs in one OR. The parity of those ORs is the only correction required.
The clocks have opposite phases in four pairs of every eight ticks,
so the remaining question is cancellation between the two groups of
path parities. No independence or asymptotic cancellation is assumed.
-/

namespace Rule30.Prize.Discrepancy
open Counter

/-- Tick zero is included. A zero contributes +1 and a one contributes −1. -/
def sign (b : Bool) : Int := 1 - 2 * (b.toNat : Int)

def D : Nat → Int
  | 0 => 0
  | n+1 => D n + sign (read n n)

theorem center (t : Nat) : read t t = run one t 0 := by
  simp [read_eq, Carrier.ray]

theorem D_step (n : Nat) : D (n+1) = D n + sign (run one n 0) := by
  rw [D, center]

/-- Parity of the OR gates encountered in n rightward steps starting
at time s and moving-frame index r. In this frame each step adds two. -/
def path (r s : Nat) : Nat → Bool
  | 0 => false
  | n+1 => path r s n ^^ (read (s+n) (r+2*n+1) || read (s+n) (r+2*n+2))

theorem transport (r s n : Nat) :
    read (s+n) (r+2*n) = (read s r ^^ path r s n) := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc, read_eq, Carrier.advance,
        show (↑(r+2*n+2) : Int)-2 = ↑(r+2*n) by omega,
        show (↑(r+2*n+2) : Int)-1 = ↑(r+2*n+1) by omega,
        ← read_eq, ← read_eq, ← read_eq, ih, path, localRule, Bool.xor_assoc]

/-- A path from the r-th moving index to the center at tick r+2j. -/
def parity (r j : Nat) := path r (r+j) j

theorem anchored (r j : Nat) :
    read (r+2*j) (r+2*j) = (read (r+j) r ^^ parity r j) := by
  have eq := transport r (r+j) j
  rwa [show r+j+j = r+2*j by omega] at eq

theorem first_taps : tap 0 = 3 ∧ tap 1 = 8 := by decide +kernel

private theorem odd_flip (s : Nat) (late : 2 ≤ s) : read (s+1) 3 = !read s 3 := by
  have f := flip 0 s (by simpa [ready, first_taps.1] using late)
  simpa [first_taps.1] using f

private theorem even_flip (s : Nat) (late : 14 ≤ s) : read (s+2) 8 = !read s 8 := by
  have f := flip 1 s (by simpa [ready, first_taps.2] using late)
  simpa [first_taps.2] using f

private theorem anchors (k : Nat) :
    read (12+4*k) 3 = false ∧ read (14+4*k) 8 = false ∧ read (15+4*k) 8 = false := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [show 12+4*(k+1) = 12+4*k+1+1+1+1 by omega,
        show 14+4*(k+1) = 14+4*k+2+2 by omega,
        show 15+4*(k+1) = 15+4*k+2+2 by omega,
        odd_flip _ (by omega), odd_flip _ (by omega), odd_flip _ (by omega),
        odd_flip _ (by omega), even_flip _ (by omega), even_flip _ (by omega),
        even_flip _ (by omega), even_flip _ (by omega)]
    simpa using ih

/-- Signed change in a pair of path parities. Equal parities cancel. -/
def change (r j d : Nat) : Int :=
  ((parity r (j+d)).toNat : Int) - (parity r j).toNat

private theorem pair (r j d : Nat) (off : read (r+j) r = false)
    (on_ : read (r+(j+d)) r = true) :
    sign (read (r+2*j) (r+2*j)) + sign (read (r+2*(j+d)) (r+2*(j+d))) =
      2 * change r j d := by
  rw [anchored, anchored, off, on_]
  unfold sign change
  cases parity r j <;> cases parity r (j+d) <;> decide

/-- Each summand compares the two phases of one clock. Their physical
time pairs in the eight-tick block are (0,4), (2,6), (1,3), (5,7). -/
def block (k : Nat) : Int :=
  change 8 (6+4*k) 2 + change 8 (7+4*k) 2 +
  change 3 (9+4*k) 1 + change 3 (11+4*k) 1

theorem block_identity (k : Nat) :
    D (20+8*k+8) = D (20+8*k) + 2 * block k := by
  obtain ⟨o, e, f⟩ := anchors k
  have a := pair 8 (6+4*k) 2 (by rwa [show 8+(6+4*k) = 14+4*k by omega])
    (by rw [show 8+(6+4*k+2) = 14+4*k+2 by omega, even_flip _ (by omega), e]; rfl)
  have b := pair 8 (7+4*k) 2 (by rwa [show 8+(7+4*k) = 15+4*k by omega])
    (by rw [show 8+(7+4*k+2) = 15+4*k+2 by omega, even_flip _ (by omega), f]; rfl)
  have c := pair 3 (9+4*k) 1 (by rwa [show 3+(9+4*k) = 12+4*k by omega])
    (by rw [show 3+(9+4*k+1) = 12+4*k+1 by omega, odd_flip _ (by omega), o]; rfl)
  have d := pair 3 (11+4*k) 1
    (by rw [show 3+(11+4*k) = 12+4*k+1+1 by omega, odd_flip _ (by omega),
          odd_flip _ (by omega), o]; rfl)
    (by rw [show 3+(11+4*k+1) = 12+4*k+1+1+1 by omega, odd_flip _ (by omega),
          odd_flip _ (by omega), odd_flip _ (by omega), o]; rfl)
  let t := 20+8*k
  rw [show 8+2*(6+4*k) = t by unfold t; omega,
      show 8+2*(6+4*k+2) = t+4 by unfold t; omega] at a
  rw [show 8+2*(7+4*k) = t+2 by unfold t; omega,
      show 8+2*(7+4*k+2) = t+6 by unfold t; omega] at b
  rw [show 3+2*(9+4*k) = t+1 by unfold t; omega,
      show 3+2*(9+4*k+1) = t+3 by unfold t; omega] at c
  rw [show 3+2*(11+4*k) = t+5 by unfold t; omega,
      show 3+2*(11+4*k+1) = t+7 by unfold t; omega] at d
  change D (t+8) = D t + 2 * block k
  rw [D, D, D, D, D, D, D, D, block]
  omega

/-- Net signed change of the anchored parities over k complete blocks. -/
def drift : Nat → Int
  | 0 => 0
  | k+1 => drift k + block k

theorem discrepancy (k : Nat) : D (20+8*k) = -2 + 2 * drift k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, block_identity, ih, drift]
    omega

theorem tail_bound (n d : Nat) : (D (n+d) - D n).natAbs ≤ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, D, sign]
    cases read (n+d) (n+d) <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- At most seven unmatched ticks in a prefix ending after the clock warmup. -/
theorem remainder (n : Nat) (late : 20 ≤ n) :
    (D n - (-2 + 2 * drift ((n-20)/8))).natAbs ≤ 7 := by
  let m := 20+8*((n-20)/8)
  have h := tail_bound m (n-m)
  rw [Nat.add_sub_of_le (show m ≤ n by unfold m; omega)] at h
  rw [← discrepancy]
  exact Nat.le_trans h (by unfold m; omega)

/-- Integer version of f(n)/n → 0. -/
def Sublinear (f : Nat → Int) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n ≥ N, k * (f n).natAbs ≤ n

/-- Problem 2 is equivalent to sublinear *signed* drift. In particular
this does not require either parity subsequence to be balanced on its own. -/
theorem balance_iff_drift : Sublinear D ↔ Sublinear drift := by
  constructor
  · intro h k
    obtain ⟨N,H⟩ := h (8*k)
    refine ⟨N+2*k+2, fun n hn => ?_⟩
    have bound := H (20+8*n) (by omega)
    rw [Nat.mul_assoc] at bound
    have le : 2 * (drift n).natAbs ≤ (D (20+8*n)).natAbs + 2 := by
      rw [discrepancy]
      omega
    have scaled := Nat.mul_le_mul_left k le
    rw [Nat.mul_add, Nat.mul_left_comm k 2, Nat.mul_comm k 2] at scaled
    omega
  · intro h k
    obtain ⟨N,H⟩ := h k
    refine ⟨20+8*(N+2*k), fun n hn => ?_⟩
    have bound := H ((n-20)/8) (by omega)
    have le : (D n).natAbs ≤ 9 + 2 * (drift ((n-20)/8)).natAbs := by
      have := remainder n (by omega)
      omega
    have scaled := Nat.mul_le_mul_left k le
    rw [Nat.mul_add, Nat.mul_left_comm k 2, Nat.mul_comm k 9] at scaled
    omega

/-! A second approach uses autocorrelations. The sums below use only
integers. In particular, both ends of a moving window are zero-padded,
so each of the n signs occurs exactly h times in the window totals. -/

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

private theorem total_congr {f g : Nat → Int} {n : Nat} (eq : ∀ i < n, f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, ih (fun i hi => eq i (by omega)), eq n (by omega)]

private theorem total_const (n : Nat) (c : Int) : total (fun _ => c) n = n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

private theorem total_add (n : Nat) (f g : Nat → Int) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

private theorem total_mul (n : Nat) (f : Nat → Int) (a : Int) :
    total (fun i => f i * a) n = total f n * a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Int.add_mul]

private theorem total_split (f : Nat → Int) (m n : Nat) :
    total f (m+n) = total f m + total (fun i => f (m+i)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [← Nat.add_assoc, total, ih, total, Int.add_assoc]

private theorem total_swap (f : Nat → Nat → Int) (n m : Nat) :
    total (fun i => total (f i) m) n = total (fun j => total (fun i => f i j) n) m := by
  induction n with
  | zero => simp [total, total_const]
  | succ n ih =>
    simp only [total]
    rw [ih, total_add]

private theorem total_nonneg {f : Nat → Int} (pos : ∀ i, 0 ≤ f i) (n : Nat) :
    0 ≤ total f n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => rw [total]; exact Int.add_nonneg ih (pos n)

private theorem total_reverse (f : Nat → Int) (n : Nat) :
    total (fun i => f (n-i)) n = total (fun i => f (i+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_comm n 1, total_split, Nat.add_comm 1 n]
    conv => rhs; rw [total, ← ih]
    simp only [total, Nat.sub_zero, Int.zero_add, Nat.add_comm 1, Nat.add_sub_add_right]
    exact Int.add_comm ..

private theorem square_nonneg (z : Int) : 0 ≤ z*z := by
  rw [← Int.natAbs_mul_self]
  omega

private theorem cauchy (f : Nat → Int) (n : Nat) :
    total f n * total f n ≤ (n : Int) * total (fun i => f i * f i) n := by
  let sq := fun i => f i * f i
  have row (j : Nat) : 0 ≤ total sq n + ((n : Int) * sq j + total f n * (-(f j + f j))) := by
    rw [← total_const, ← total_mul, ← total_add, ← total_add]
    apply total_nonneg
    intro i
    have pos := square_nonneg (f i - f j)
    simp only [sq, Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.mul_add,
      Int.mul_comm (f j) (f i)] at *
    omega
  have good (j : Nat) :
      0 ≤ total sq n + (sq j * (n : Int) + f j * (-(total f n + total f n))) := by
    rw [Int.mul_comm (sq j), Int.mul_neg, Int.mul_add,
        Int.mul_comm (f j) (total f n)]
    have h := row j
    rw [Int.mul_neg, Int.mul_add] at h
    exact h
  have pos := total_nonneg good n
  rw [total_add, total_const, total_add, total_mul, total_mul, Int.mul_neg, Int.mul_add,
      Int.mul_comm (total sq n) (n : Int)] at pos
  unfold sq at pos
  omega

def sample (t : Nat) : Int := sign (read t t)

private theorem sample_sum (n : Nat) : total sample n = D n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih, D]; rfl

private def delay (f : Nat → Int) (n i t : Nat) : Int :=
  if i ≤ t ∧ t < i+n then f (t-i) else 0

private theorem total_zero {f : Nat → Int} {n : Nat} (zero : ∀ i < n, f i = 0) :
    total f n = 0 := by
  have h : total f n = total (fun _ => 0) n := total_congr zero
  rw [h, total_const, Int.mul_zero]

private theorem delay_sum (f : Nat → Int) (n i m : Nat) (le : i+n ≤ m) :
    total (delay f n i) m = total f n := by
  have a : total (delay f n i) i = 0 := total_zero fun t ht =>
    if_neg fun h => Nat.not_le.mpr ht h.1
  have b : total (fun t => delay f n i (i+t)) n = total f n := by
    apply total_congr
    intro t ht
    simp [delay, ht, Nat.add_sub_cancel_left]
  have c : total (fun t => delay f n i (i+n+t)) (m-(i+n)) = 0 := by
    apply total_zero
    intro t _
    exact if_neg (by omega)
  rw [← Nat.add_sub_of_le le, total_split, c, total_split, a, b]
  omega

/-- Aperiodic autocorrelation. Every mismatch contributes −1. -/
def correlation (n d : Nat) := total (fun t => sample (t+d) * sample t) (n-d)

/-- Count unlike pairs of center bits at distance d in the prefix. -/
def mismatches (n d : Nat) :=
  total (fun t => if run one (t+d) 0 = run one t 0 then 0 else 1) (n-d)

theorem correlation_mismatches (n d : Nat) :
    correlation n d = ((n-d : Nat) : Int) - 2 * mismatches n d := by
  have point (t : Nat) : sample (t+d) * sample t =
      1 + (if run one (t+d) 0 = run one t 0 then (0 : Int) else 1) * (-2) := by
    rw [sample, sample, center, center]
    cases run one (t+d) 0 <;> cases run one t 0 <;> decide
  simp only [correlation, point, total_add, total_mul, total_const, Int.mul_one, mismatches]
  omega

theorem correlation_zero (n : Nat) : correlation n 0 = n := by
  have one (t : Nat) : sample (t+0) * sample t = 1 := by
    simp only [sample, sign, Nat.add_zero]
    cases read t t <;> decide
  simp only [correlation, one, total_const, Int.mul_one, Nat.sub_zero]

private theorem delay_product (n i j m : Nat) (ij : i ≤ j) (le : j+n ≤ m) :
    total (fun t => delay sample n i t * delay sample n j t) m = correlation n (j-i) := by
  unfold correlation
  rw [← delay_sum _ (n-(j-i)) j m (by omega)]
  apply total_congr
  intro t _
  unfold delay
  by_cases h : j ≤ t ∧ t < j+(n-(j-i))
  · rw [if_pos (show i ≤ t ∧ t < i+n by omega),
        if_pos (show j ≤ t ∧ t < j+n by omega), if_pos h,
        show t-i = t-j+(j-i) by omega]
  · rw [if_neg h]
    by_cases t₀ : j ≤ t
    · rw [if_neg (show ¬ (i ≤ t ∧ t < i+n) by omega), Int.zero_mul]
    · rw [if_neg (show ¬ (j ≤ t ∧ t < j+n) by omega), Int.mul_zero]

/-- The sum of the signs in the h-tick window ending at t. -/
def window (n h t : Nat) := total (fun i => delay sample n i t) h

private theorem window_sum (n h m : Nat) (le : n+h ≤ m+1) :
    total (window n h) m = (h : Int) * D n := by
  have same : total (window n h) m = total (fun i => total (delay sample n i) m) h :=
    total_swap (fun t i => delay sample n i t) m h
  rw [same, ← total_const]
  apply total_congr
  intro i hi
  rw [delay_sum _ _ _ _ (by omega), sample_sum]

private theorem cross_sum (n h m : Nat) (le : h+n ≤ m) :
    total (fun t => window n h t * delay sample n h t) m =
      total (fun i => correlation n (i+1)) h := by
  let cross := fun t i => delay sample n i t * delay sample n h t
  have equip : total (fun t => window n h t * delay sample n h t) m =
      total (fun t => total (cross t) h) m := by
    apply total_congr
    intro t _
    exact (total_mul _ _ _).symm
  rw [equip, total_swap, ← total_reverse]
  apply total_congr
  intro i hi
  exact delay_product n i h m (by omega) le

/-- Triangularly weighted lag sum. Each positive lag d < h gets
coefficient 2(h−d), and the zero lag gets coefficient h. -/
def energy (n h : Nat) :=
  total (fun k => (n : Int) + total (fun i => correlation n (i+1)) k * 2) h

theorem energy_identity (n h m : Nat) (le : n+h ≤ m+1) :
    total (fun t => window n h t * window n h t) m = energy n h := by
  induction h with
  | zero => simp [window, energy, total, total_const]
  | succ h ih =>
    have expand (t : Nat) : window n (h+1) t * window n (h+1) t =
        window n h t * window n h t +
        (delay sample n h t * delay sample n h t +
          window n h t * delay sample n h t * 2) := by
      rw [show window n (h+1) t = window n h t + delay sample n h t by rfl,
          Int.add_mul, Int.mul_add, Int.mul_add,
          Int.mul_comm (delay sample n h t) (window n h t)]
      omega
    have hh : h+n ≤ m := by omega
    simp only [expand]
    rw [total_add, total_add, total_mul, ih (by omega), delay_product _ _ _ _ (by omega) hh,
        Nat.sub_self, correlation_zero, cross_sum _ _ _ hh]
    rfl

/-- Finite van der Corput inequality for the single black cell.
No independent sampling or unknown correlations are used here. -/
theorem window_bound (n h : Nat) :
    ((h : Int) * D n) * (h * D n) ≤ ((n+h-1 : Nat) : Int) * energy n h := by
  have le : n+h ≤ n+h-1+1 := by omega
  have bound := cauchy (window n h) (n+h-1)
  rwa [window_sum _ _ _ le, energy_identity _ _ _ le] at bound

/-- The two endpoints are cut off at n before taking the difference. -/
theorem window_prefix (n h t : Nat) :
    window n h t = D (min n (t+1)) - D (min n (t+1-h)) := by
  induction h with
  | zero => simp [window, total]
  | succ h ih =>
    rw [show window n (h+1) t = window n h t + delay sample n h t by rfl, ih, delay]
    by_cases live : h ≤ t ∧ t < h+n
    · rw [if_pos live, show min n (t+1-h) = t-h+1 by omega,
        show min n (t+1-(h+1)) = t-h by omega, D, sample]
      omega
    · rw [if_neg live, show min n (t+1-h) = min n (t+1-(h+1)) by omega, Int.add_zero]

private theorem energy_nonneg (n h : Nat) : 0 ≤ energy n h := by
  rw [← energy_identity n h (n+h-1) (by omega)]
  exact total_nonneg (fun _ => square_nonneg _) _

/-- A finite autocorrelation certificate for any requested accuracy 1/k. -/
theorem balance_certificate (n h k : Nat) (pos : 0 < h) (le : h ≤ n)
    (small : 2 * (k*k) * (energy n h).natAbs ≤ n * (h*h)) :
    k * (D n).natAbs ≤ n := by
  have w : (h * (D n).natAbs) * (h * (D n).natAbs) ≤ (n+h-1) * (energy n h).natAbs := by
    have bound := window_bound n h
    rw [← Int.natAbs_mul_self, Int.natAbs_mul] at bound
    rw [← Int.ofNat_le, Int.ofNat_mul (n+h-1), Int.natAbs_of_nonneg (energy_nonneg n h)]
    exact bound
  have s : (h*h) * ((k*(D n).natAbs) * (k*(D n).natAbs)) ≤ (h*h) * (n*n) := by
    calc
      _ = k*k * ((h * (D n).natAbs) * (h * (D n).natAbs)) := by ac_rfl
      _ ≤ k*k * ((n+h-1) * (energy n h).natAbs) := Nat.mul_le_mul_left _ w
      _ ≤ k*k * ((2*n) * (energy n h).natAbs) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = n * (2 * (k*k) * (energy n h).natAbs) := by ac_rfl
      _ ≤ n * (n * (h*h)) := Nat.mul_le_mul_left _ small
      _ = _ := by ac_rfl
  have sq := Nat.le_of_mul_le_mul_left s (Nat.mul_pos pos pos)
  exact Nat.le_of_not_lt fun bad => (Nat.not_lt.mpr sq) (Nat.mul_lt_mul_of_lt_of_lt bad bad)

private theorem uniform_prefix (h : Sublinear D) (k : Nat) :
    ∃ N : Nat, ∀ n ≥ N, ∀ t ≤ n, k * (D t).natAbs ≤ n := by
  obtain ⟨N,hn⟩ := h k
  refine ⟨k*N, fun n late t ht => ?_⟩
  by_cases enough : N ≤ t
  · exact Nat.le_trans (hn t enough) ht
  have lim := tail_bound 0 t
  simp only [Nat.zero_add, D, Int.sub_zero] at lim
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans lim (by omega))) late

private theorem sum_bound {f : Nat → Int} {a : Int} (bound : ∀ i, f i ≤ a) (m : Nat) :
    total f m ≤ (m : Int) * a := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [total, Int.natCast_succ, Int.add_mul, Int.one_mul]
    exact Int.add_le_add ih (bound m)

private theorem energy_small (n h k : Nat) (le : h ≤ n)
    (uniform : ∀ t ≤ n, (4*k) * (D t).natAbs ≤ n) :
    2 * (k*k) * (energy n h).natAbs ≤ n * (n*n) := by
  have each (t : Nat) : (2*k) * (window n h t).natAbs ≤ n := by
    rw [window_prefix]
    have a := uniform (min n (t+1)) (by omega)
    have b := uniform (min n (t+1-h)) (by omega)
    have diff : (D (min n (t+1)) - D (min n (t+1-h))).natAbs ≤
        (D (min n (t+1))).natAbs + (D (min n (t+1-h))).natAbs := by omega
    have scaled := Nat.mul_le_mul_left (2*k) diff
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc] at scaled
    rw [Nat.mul_assoc] at a b
    rw [Nat.mul_assoc]
    omega
  have sq (t : Nat) :
      (window n h t * window n h t) * (↑(4 * (k*k) : Nat) : Int) ≤ ↑(n*n : Nat) := by
    rw [← Int.natAbs_mul_self, ← Int.ofNat_mul, Int.ofNat_le]
    have b := Nat.mul_le_mul (each t) (each t)
    rw [show (4 : Nat) = 2*2 by decide]
    calc
      _ = (2*k * (window n h t).natAbs) * (2*k * (window n h t).natAbs) := by ac_rfl
      _ ≤ _ := b
  have total_sq := sum_bound sq (n+h-1)
  rw [total_mul, energy_identity _ _ _ (by omega), ← Int.natAbs_of_nonneg (energy_nonneg n h),
      ← Int.ofNat_mul, ← Int.ofNat_mul, Int.ofNat_le, Nat.mul_comm, Nat.mul_assoc] at total_sq
  have hi := Nat.le_trans total_sq (Nat.mul_le_mul_right (n*n) (show n+h-1 ≤ 2*n by omega))
  rw [Nat.mul_assoc 2 n] at hi
  rw [Nat.mul_assoc 2]
  omega

/-- Small triangular autocorrelation sums suffice, even when the window
size depends on the prefix. Conversely, balance gives such certificates
at the full prefix width. A proof of either condition remains open. -/
theorem balance_iff_energy : Sublinear D ↔
    ∀ k : Nat, ∃ N : Nat, ∀ n ≥ N, ∃ h : Nat, 0 < h ∧ h ≤ n ∧
      2 * (k*k) * (energy n h).natAbs ≤ n * (h*h) := by
  constructor
  · intro bal k
    obtain ⟨N,hn⟩ := uniform_prefix bal (4*k)
    exact ⟨N+1, fun n late =>
      ⟨n, by omega, Nat.le_refl _, energy_small n n k (Nat.le_refl _) (hn n (by omega))⟩⟩
  · intro cond k
    obtain ⟨N,hn⟩ := cond k
    refine ⟨N, fun n late => ?_⟩
    obtain ⟨h, pos, le, small⟩ := hn n late
    exact balance_certificate n h k pos le small

end Rule30.Prize.Discrepancy
