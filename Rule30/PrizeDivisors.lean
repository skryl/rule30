import Rule30.PrizeLinear
import Rule30.PrizeWindows

/-!
Costed integer arithmetic on a single numerical index. Registers may be
reused. Division must be exact, and every zero test is recorded. Even
when adding, subtracting and multiplying for free, the divisors and
nonzero tested registers have a measurable aggregate bit cost.

The congruence argument works for arbitrary moduli. It treats a first
control divergence separately from executions following the same path.
See PRIZE_DIVISORS.md for the model and the asymptotic prime-path argument.
-/
namespace Rule30.PrizeDivisors

abbrev State := Nat → Int

def init (t : Nat) : State := fun r => if r = 0 then t else 0

def put (x : State) (i : Nat) (z : Int) : State := fun r => if r = i then z else x r

inductive Op where
  | lit (z : Int)
  | add (i j : Nat)
  | sub (i j : Nat)
  | mul (i j : Nat)

def Op.eval (x : State) : Op → Int
  | .lit z => z
  | .add i j => x i + x j
  | .sub i j => x i - x j
  | .mul i j => x i * x j

inductive Program where
  | ret (r : Nat)
  | set (dst : Nat) (op : Op) (next : Program)
  | divide (dst num den : Nat) (next : Program)
  | check (r : Nat) (zero nonzero : Program)
  | parity (r : Nat) (even odd : Program)

/-- Select the allowed test family. The same-path lemma covers both. -/
def Program.tests (zero even : Bool) : Program → Prop
  | .ret _ => True
  | .set _ _ p | .divide _ _ _ p => p.tests zero even
  | .check _ a b => zero = true ∧ a.tests zero even ∧ b.tests zero even
  | .parity _ a b => even = true ∧ a.tests zero even ∧ b.tests zero even

/-- Binary magnitude length of a nonzero register. -/
def width (z : Int) := z.natAbs.log2 + 1

/-- Runs records the output, test outcomes, signed product of exact
divisors, signed product of nonzero test operands, and total charged bits.
Zero operands and parity tests are free. All omitted costs are nonnegative. -/
inductive Runs : Program → State → Int → List Bool → Int → Int → Nat → Prop
  | ret (x : State) (r : Nat) : Runs (.ret r) x (x r) [] 1 1 0
  | set {x dst op next z w D E C}
      (rest : Runs next (put x dst (Op.eval x op)) z w D E C) :
      Runs (.set dst op next) x z w D E C
  | divide {x dst num den next z w D E C q}
      (live : x den ≠ 0) (exact : x num = x den * q)
      (rest : Runs next (put x dst q) z w D E C) :
      Runs (.divide dst num den next) x z w (x den * D) E (width (x den) + C)
  | yes {x r zero nonzero z w D E C}
      (hit : x r = 0) (rest : Runs zero x z w D E C) :
      Runs (.check r zero nonzero) x z (true::w) D E C
  | no {x r zero nonzero z w D E C}
      (miss : x r ≠ 0) (rest : Runs nonzero x z w D E C) :
      Runs (.check r zero nonzero) x z (false::w) D (x r * E) (width (x r) + C)

  | even {x r even odd z w D E C}
      (bit : x r % 2 = 0) (rest : Runs even x z w D E C) :
      Runs (.parity r even odd) x z (true::w) D E C
  | odd {x r even odd z w D E C}
      (bit : x r % 2 ≠ 0) (rest : Runs odd x z w D E C) :
      Runs (.parity r even odd) x z (false::w) D E C

variable {x y : State} {m A B z z' D E D' E' : Int} {p : Program} {C C' : Nat}
  {w w' : List Bool}

private theorem extra {v : Int} (h : m ∣ v) (b : Int) : m ∣ v*b := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k*b,by rw [hk,Int.mul_assoc]⟩

theorem Runs.cost (h : Runs p x z w D E C) :
    D ≠ 0 ∧ E ≠ 0 ∧ D.natAbs * E.natAbs ≤ 2^C := by
  induction h with
  | ret => decide
  | set _ ih | yes _ _ ih | even _ _ ih | odd _ _ ih => exact ih
  | @divide x dst num den _ _ _ D E C q live exact _ ih =>
    refine ⟨Int.mul_ne_zero live ih.1,ih.2.1,?_⟩
    rw [Int.natAbs_mul,Nat.mul_assoc,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_log2_self) ih.2.2
  | @no x r _ _ _ _ D E C miss _ ih =>
    refine ⟨ih.1,Int.mul_ne_zero miss ih.2.1,?_⟩
    rw [Int.natAbs_mul,← Nat.mul_assoc,Nat.mul_comm D.natAbs, Nat.mul_assoc,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_log2_self) ih.2.2

/-- A multiplies every register difference into a multiple of m. -/
def Together (m A : Int) (x y : State) := ∀ i, m ∣ A * (x i - y i)

theorem Together.op (h : Together m A x y) (op : Op) :
    m ∣ A * (op.eval x - op.eval y) := by
  cases op with
  | lit => simp [Op.eval]
  | add i j =>
    simp only [Op.eval]
    rw [show x i + x j - (y i + y j) = (x i-y i)+(x j-y j) by omega, Int.mul_add]
    exact Int.dvd_add (h i) (h j)
  | sub i j =>
    simp only [Op.eval]
    rw [show x i - x j - (y i - y j) = (x i-y i)-(x j-y j) by omega, Int.mul_sub]
    exact Int.dvd_sub (h i) (h j)
  | mul i j =>
    have eq : x i*x j-y i*y j = (x i-y i)*x j + (x j-y j)*y i := by
      rw [Int.sub_mul,Int.sub_mul,Int.mul_comm (x j) (y i),Int.mul_comm (y j) (y i)]
      omega
    simp only [Op.eval]
    rw [eq,Int.mul_add,← Int.mul_assoc,← Int.mul_assoc]
    exact Int.dvd_add (extra (h i) _) (extra (h j) _)

theorem Together.write (h : Together m A x y) (dst : Nat) (op : Op) :
    Together m A (put x dst (op.eval x)) (put y dst (op.eval y)) := by
  intro i
  by_cases eq : i = dst
  · simpa [put,eq] using h.op op
  simpa [put,eq] using h i

/-- Clearing one denominator at the first endpoint suffices, even when
the denominator at the other endpoint takes a different value. -/
theorem Together.divide (h : Together m A x y) {dst num den : Nat} {u v : Int}
    (a : x num = x den * u) (b : y num = y den * v) :
    Together m (A*x den) (put x dst u) (put y dst v) := by
  intro i
  by_cases eq : i = dst
  · have div : x den * (u-v) = (x num-y num) - (x den-y den)*v := by
      rw [a,b,Int.mul_sub,Int.sub_mul]
      omega
    simp only [put,eq,if_true]
    rw [Int.mul_assoc,div,Int.mul_sub,← Int.mul_assoc A]
    exact Int.dvd_sub (h num) (extra (h den) _)
  simp only [put,if_neg eq]
  rw [Int.mul_comm A,Int.mul_assoc,Int.mul_comm]
  exact extra (h i) _

/-- Common control leaves a divisibility constraint at either endpoint
separately. In particular, changing an output bit forces the entire input
difference to divide the product of divisors at the first endpoint. -/
theorem Runs.same (left : Runs p x z w D E C) (right : Runs p y z' w' D' E' C')
    (path : w = w') (h : Together m A x y) : m ∣ A * D * (z-z') := by
  induction left generalizing A y z' w' D' E' C' with
  | ret x r =>
    cases right
    simpa using h r
  | set rest ih =>
    cases right with
    | set r => exact ih r path (h.write _ _)
  | divide live exact rest ih =>
    cases right with
    | divide _ eq r =>
      rw [← Int.mul_assoc A]
      exact ih r path (h.divide exact eq)
  | yes hit rest ih =>
    cases right with
    | yes _ r => exact ih r (List.cons.inj path).2 h
    | no => simp at path
  | no miss rest ih =>
    cases right with
    | no _ r => exact ih r (List.cons.inj path).2 h
    | yes => simp at path

  | even bit rest ih =>
    cases right with
    | even _ r => exact ih r (List.cons.inj path).2 h
    | odd => simp at path
  | odd bit rest ih =>
    cases right with
    | odd _ r => exact ih r (List.cons.inj path).2 h
    | even => simp at path

private theorem failed_test {u : Int} (h : m ∣ A*u) : m ∣ A*D*(u*E) := by
  rw [show A*D*(u*E) = A*u*(D*E) by ac_rfl]
  exact extra h _

private theorem passed_test {u : Int} (h : m ∣ A*D*E) : m ∣ A*D*(u*E) := by
  rw [show A*D*(u*E) = A*D*E*u by ac_rfl]
  exact extra h _

/-- An odd multiplier cannot cancel a power of two. -/
private theorem odd_cancel {u : Int} (odd : u%2 ≠ 0) (h : (2:Int)^k ∣ A*u) :
    (2:Int)^k ∣ A := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ,Int.mul_comm] at h ⊢
    have off := Int.emod_eq_zero_of_dvd
      (Int.dvd_trans (Int.dvd_mul_right 2 _) h)
    rw [Int.mul_emod, show u%2 = 1 by omega, Int.mul_one] at off
    obtain ⟨B,eq⟩ := Int.dvd_of_emod_eq_zero (show A%2 = 0 by omega)
    rw [eq,Int.mul_assoc,Int.mul_dvd_mul_iff_left (by decide : (2:Int) ≠ 0)] at h
    rw [eq,Int.mul_dvd_mul_iff_left (by decide : (2:Int) ≠ 0)]
    exact ih h

/-- The accumulated product before each parity test on this execution
must retain a factor of two in the modulus. Divisors after the last
parity test need no restriction. A zero test can occur at any time. -/
def Guarded (k : Nat) : Program → State → Int → Prop
  | .ret _, _, _ => True
  | .set dst op next, x, A => Guarded k next (put x dst (Op.eval x op)) A
  | .divide dst num den next, x, A =>
    ∀ q, x num = x den * q → Guarded k next (put x dst q) (A*x den)
  | .check r a b, x, A => if x r = 0 then Guarded k a x A else Guarded k b x A
  | .parity r a b, x, A => ¬ (2:Int)^k ∣ A ∧
    (if x r % 2 = 0 then Guarded k a x A else Guarded k b x A)

private theorem no_parity {k : Nat} (h : p.tests true false) : Guarded k p x A := by
  induction p generalizing x A with
  | ret => trivial
  | set _ _ _ ih => exact ih h
  | divide _ _ _ _ ih => exact fun _ _ => ih h
  | check _ _ _ a b =>
    rw [Guarded]
    split
    · exact a h.2.1
    · exact b h.2.2
  | parity => simp [Program.tests] at h

/-- At the first different zero test, charge its nonzero operand and
the divisors on that same execution. Neither later path need agree. -/
theorem Runs.guarded_different {k : Nat} (left : Runs p x z w D E C) (right : Runs p y z' w' D' E' C')
    (safe : Guarded k p x A) (res : (2:Int)^k ∣ m) (path : w ≠ w')
    (h : Together m A x y) (rev : Together m B y x) :
    m ∣ A*D*E ∨ m ∣ B*D'*E' := by
  induction left generalizing A B y z' w' D' E' C' with
  | ret => cases right; contradiction
  | set rest ih =>
    cases right with
    | set r => exact ih r safe path (h.write _ _) (rev.write _ _)
  | divide live eq rest ih =>
    cases right with
    | divide _ eq' r =>
      rw [← Int.mul_assoc A,← Int.mul_assoc B]
      exact ih r (safe _ eq) path (h.divide eq eq') (rev.divide eq' eq)
  | @yes x i _ _ _ _ _ _ _ hit rest ih =>
    cases right with
    | yes _ r => exact ih r (by simpa [Guarded,hit] using safe) (fun e => path (by rw [e])) h rev
    | no _ _ =>
      have v := rev i
      rw [hit,Int.sub_zero] at v
      exact .inr (failed_test v)
  | @no x i _ _ _ _ d e _ miss rest ih =>
    cases right with
    | yes hit _ =>
      have v := h i
      rw [hit,Int.sub_zero] at v
      exact .inl (failed_test v)
    | no _ r =>
      rcases ih r (by simpa [Guarded,miss] using safe) (fun e => path (by rw [e])) h rev with l | u
      · exact .inl (passed_test l)
      · exact .inr (passed_test u)

  | @even x i _ _ _ _ _ _ _ bit rest ih =>
    simp only [Guarded,bit,if_true] at safe
    cases right with
    | even _ r => exact ih r safe.2 (fun e => path (by rw [e])) h rev
    | odd miss _ => exact False.elim (safe.1 (odd_cancel (by omega) (Int.dvd_trans res (h i))))
  | @odd x i _ _ _ _ _ _ _ bit rest ih =>
    simp only [Guarded,if_neg bit] at safe
    cases right with
    | odd _ r => exact ih r safe.2 (fun e => path (by rw [e])) h rev
    | even hit _ => exact False.elim (safe.1 (odd_cancel (by omega) (Int.dvd_trans res (h i))))

theorem Runs.different (left : Runs p x z w D E C) (right : Runs p y z' w' D' E' C')
    (only : p.tests true false) (path : w ≠ w') (h : Together m A x y) (rev : Together m B y x) :
    m ∣ A*D*E ∨ m ∣ B*D'*E' :=
  left.guarded_different right (no_parity (k:=0) only) (by simp) path h rev

theorem Together.swap (h : Together m A x y) : Together m A y x := by
  intro i
  rw [show y i - x i = -(x i - y i) by omega, Int.mul_neg, Int.dvd_neg]
  exact h i

theorem initial (i j : Nat) : Together ((i:Int)-j) 1 (init i) (init j) := by
  intro r
  by_cases z : r = 0
  · simp [init,z]
  simp [init,z]

open PrizeLinear (center history history_bit)

def answer (i : Nat) : Int := (center i).toNat

variable {i j N s n k : Nat}

/-- For any lag with different center values, a shared path has to clear
that lag at each endpoint independently. -/
theorem Runs.lag (left : Runs p (init i) (answer i) w D E C)
    (right : Runs p (init j) (answer j) w D' E' C') (diff : center i ≠ center j) :
    ((i:Int)-j).natAbs ∣ D.natAbs := by
  have div := left.same right rfl (initial i j)
  apply Int.natAbs_dvd_natAbs.mpr
  cases a : center i <;> cases b : center j <;>
    simp [answer,a,b] at diff div <;> assumption

/-- A combination of zero and guarded parity tests still forces the
full lag to be paid at one endpoint within a residue class. -/
theorem Runs.guarded_crossing (left : Runs p (init i) (answer i) w D E C)
    (right : Runs p (init j) (answer j) w' D' E' C')
    (safe : Guarded k p (init i) 1) (res : (2:Int)^k ∣ (i:Int)-j)
    (diff : center i ≠ center j) :
    ((i:Int)-j).natAbs ∣ D.natAbs * E.natAbs ∨
    ((i:Int)-j).natAbs ∣ D'.natAbs * E'.natAbs := by
  by_cases path : w = w'
  · subst w'
    exact .inl (Nat.dvd_mul_right_of_dvd (left.lag right diff) _)
  have split := left.guarded_different right safe res path (initial i j) (initial i j).swap
  simpa only [Int.one_mul, ← Int.natAbs_mul, Int.natAbs_dvd_natAbs] using split

/-- With data-dependent control, at least one endpoint still pays. -/
theorem Runs.crossing (left : Runs p (init i) (answer i) w D E C)
    (right : Runs p (init j) (answer j) w' D' E' C') (only : p.tests true false)
    (diff : center i ≠ center j) :
    ((i:Int)-j).natAbs ∣ D.natAbs * E.natAbs ∨
    ((i:Int)-j).natAbs ∣ D'.natAbs * E'.natAbs :=
  left.guarded_crossing right (no_parity (k:=0) only) (by simp) diff

/-- Compare a specified input against an interval of inputs. Every
opposite color on its path contributes a distance to the lcm. -/
def bill (bits i s : Nat) : Nat → Nat
  | 0 => 1
  | n+1 =>
    let b := bill bits i s n
    if bits.testBit i = bits.testBit (s+n) then b else Nat.lcm b ((i:Int)-(s+n:Nat)).natAbs

def Matches (p : Program) (w : List Bool) (s n : Nat) :=
  ∀ j, s ≤ j → j < s+n → ∃ D E C, Runs p (init j) (answer j) w D E C

theorem Runs.bill_dvd (left : Runs p (init i) (answer i) w D E C)
    (all : Matches p w s n) (inside : i < N) (endpt : s+n ≤ N) :
    bill (history N) i s n ∣ D.natAbs := by
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    have old := ih (fun j lo hi => all j lo (by omega)) (by omega)
    rw [bill,history_bit inside,history_bit (show s+n < N by omega)]
    split
    · exact old
    rename_i diff
    obtain ⟨_,_,_,right⟩ := all (s+n) (by omega) (by omega)
    exact Nat.lcm_dvd old (left.lag right diff)

/-- A large lcm lower-bounds the divisor product itself and hence also
the charged bit count, without relying on the size of the test product. -/
theorem Runs.lower (left : Runs p (init i) (answer i) w D E C)
    (all : Matches p w s n) (inside : i < N) (endpt : s+n ≤ N)
    (large : 2^k < bill (history N) i s n) : 2^k < D.natAbs ∧ k < C := by
  obtain ⟨hD,hE,price⟩ := left.cost
  have gt := Nat.lt_of_lt_of_le large (Nat.le_of_dvd (Int.natAbs_pos.mpr hD)
    (left.bill_dvd all inside endpt))
  refine ⟨gt,?_⟩
  have grow := Nat.le_mul_of_pos_right D.natAbs (Int.natAbs_pos.mpr hE)
  exact Nat.lt_of_not_ge fun le => Nat.not_lt_of_ge
    (Nat.le_trans grow (Nat.le_trans price (Nat.pow_le_pow_right (by decide) le))) gt

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem audit :
    2^1031 < bill (history 1024) 0 0 1024 ∧
    2^482 < bill (history 1024) 1023 512 512 := by decide +kernel

set_option exponentiation.threshold 1200 in
/-- On one shared path for the first 1,024 indices, even input zero
requires divisors of total binary length at least 1,032. -/
theorem padded (left : Runs p (init 0) (answer 0) w D E C) (all : Matches p w 0 1024) :
    2^1031 < D.natAbs ∧ 1032 ≤ C :=
  left.lower all (by decide : 0 < 1024) (by decide) audit.1

set_option exponentiation.threshold 1200 in
/-- Ten-bit inputs with no leading zeros. -/
theorem canonical (left : Runs p (init 1023) (answer 1023) w D E C)
    (all : Matches p w 512 512) : 2^482 < D.natAbs ∧ 483 ≤ C :=
  left.lower all (by decide : 1023 < 1024) (by decide) audit.2

/-- Parity tests of computed registers cannot distinguish the inputs
while a factor of two remains after cancelling all preceding divisors. -/
theorem Runs.parity_path (left : Runs p x z w D E C) (right : Runs p y z' w' D' E' C')
    (only : p.tests false true) (h : Together ((2:Int)^k) A x y)
    (safe : Guarded k p x A) : w = w' := by
  induction left generalizing A y z' w' D' E' C' with
  | ret => cases right; rfl
  | set rest ih =>
    cases right with
    | set r => exact ih r only (h.write _ _) safe
  | divide live eq rest ih =>
    cases right with
    | divide _ eq' r =>
      exact ih r only (h.divide eq eq') (safe _ eq)
  | yes | no => simp [Program.tests] at only
  | @even x i _ _ _ _ _ _ _ bit rest ih =>
    cases right with
    | even _ r => exact congrArg (true :: ·) (ih r only.2.1 h (by simpa [bit] using safe.2))
    | odd miss _ => exact False.elim (safe.1 (odd_cancel (by omega) (h i)))
  | @odd x i _ _ _ _ _ _ _ bit rest ih =>
    cases right with
    | odd _ r => exact congrArg (false :: ·) (ih r only.2.2 h (by simpa [bit] using safe.2))
    | even hit _ => exact False.elim (safe.1 (odd_cancel (by omega) (h i)))

theorem Runs.same_residue (left : Runs p (init i) z w D E C)
    (right : Runs p (init j) z' w' D' E' C') (only : p.tests false true)
    (same : (2:Int)^k ∣ (i:Int)-j) (safe : Guarded k p (init i) 1) : w = w' := by
  apply left.parity_path right only (A:=1) (k:=k)
  · intro r
    exact Int.dvd_trans same (initial i j r)
  exact safe

/-- A canonical range of a given length, using the value of its
least element as parameter. -/
def Mixed (a : Nat) :=
  ∃ i j, a ≤ i ∧ i < 2*a ∧ a ≤ j ∧ j < 2*a ∧ center i ≠ center j

/-- Applied to a = 2^(n-1), one of two consecutive binary lengths
contains both colors, even if different programs are used at each length. -/
theorem mixed_blocks {a : Nat} (old : 8 ≤ a) : Mixed a ∨ Mixed (2*a) := by
  obtain ⟨i,ilo,ihi,hi⟩ := Center.center_window true old
  simp only [if_true] at ihi
  by_cases side : i < 2*a
  · obtain ⟨j,jlo,jhi,hj⟩ := Center.center_window false old
    simp at jhi
    exact .inl ⟨i,j,ilo,side,jlo,by omega,by simp [center,hi,hj]⟩
  · obtain ⟨j,jlo,jhi,hj⟩ := Center.center_window false (s:=2*a) (by omega)
    simp at jhi
    exact .inr ⟨i,j,by omega,by omega,jlo,by omega,by simp [center,hi,hj]⟩

/-! ## Aggregate charges with arbitrary zero tests -/

private def smallcount (bits : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => smallcount bits r + (bits.testBit r).toNat

/-- Four bits per byte value, certified independently by `lookup`. -/
private def table := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

private def bytecount (bits : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => bytecount bits r + ((table >>> (4*((bits >>> (8*r)) &&& 255))) &&& 15)

/-- The lag raised to the number of different pairs among the first
r comparisons. Packed evaluation counts mismatches eight at a time. -/
def lagFee (bits s d r : Nat) : Nat :=
  let u := (bits >>> s) ^^^ (bits >>> (s+d))
  d ^ bytecount (u &&& (Plan.Packed.ones r)) ((r+7)/8)

/-- Lcm of fees for the r largest positive lags in an interval
of length n. We use only r with 2*r ≤ n. -/
def ledger (bits s n : Nat) : Nat → Nat
  | 0 => 1
  | r+1 => Nat.lcm (ledger bits s n r) (lagFee bits s (n-(r+1)) (r+1))

open Plan.Packed (ones ones_bit)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
private theorem lookup : ∀ b : Fin 256, (table >>> (4*b.val)) &&& 15 = smallcount b.val 8 :=
  by decide +kernel

private theorem smallcount_add (bits s : Nat) {r : Nat} (hr : r ≤ 8) :
    smallcount bits s + smallcount ((bits >>> s) &&& ones 8) r = smallcount bits (s+r) := by
  induction r with
  | zero => simp [smallcount]
  | succ r ih =>
    rw [smallcount, ← Nat.add_assoc, ih (by omega), ← Nat.add_assoc, smallcount]
    simp [Nat.testBit_and, ones_bit, show r < 8 by omega,Nat.testBit_shiftRight]

private theorem counted (bits r : Nat) : bytecount bits r = smallcount bits (8*r) := by
  induction r with
  | zero => simp [bytecount,smallcount]
  | succ r ih =>
    have fit : (bits >>> (8*r)) &&& 255 < 256 := Nat.lt_succ_of_le Nat.and_le_right
    have good := lookup ⟨_,fit⟩
    simp only at good
    rw [bytecount,ih,good,Nat.mul_succ]
    exact smallcount_add bits _ (Nat.le_refl 8)

private theorem masked (bits k r : Nat) :
    smallcount (bits &&& ones k) r = smallcount bits (min r k) := by
  induction r with
  | zero => simp [smallcount]
  | succ r ih =>
    rw [smallcount,ih]
    by_cases h : r < k
    · rw [Nat.min_eq_left (by omega : r ≤ k),Nat.min_eq_left (by omega : r+1 ≤ k), smallcount]
      simp [Nat.testBit_and, ones_bit,h]
    · rw [Nat.min_eq_right (by omega : k ≤ r), Nat.min_eq_right (by omega : k ≤ r+1)]
      simp [Nat.testBit_and, ones_bit,h]

private theorem lagFee_eq (bits s d r : Nat) :
    lagFee bits s d r = d ^ smallcount ((bits >>> s) ^^^ (bits >>> (s+d))) r := by
  unfold lagFee
  dsimp only
  rw [counted, masked, Nat.min_eq_right (by omega : r ≤ 8*((r+7)/8))]

theorem lagFee_zero (bits s d : Nat) : lagFee bits s d 0 = 1 := by
  simp [lagFee_eq,smallcount]

theorem lagFee_step (bits s d r : Nat) :
    lagFee bits s d (r+1) = if bits.testBit (s+r) = bits.testBit (s+d+r)
      then lagFee bits s d r else lagFee bits s d r * d := by
  rw [lagFee_eq, lagFee_eq, smallcount, Nat.testBit_xor, Nat.testBit_shiftRight,
    Nat.testBit_shiftRight]
  cases bits.testBit (s+r) <;> cases bits.testBit (s+d+r) <;> simp [Nat.pow_succ]

/-- Executions on a whole interval may have different control paths.
At each input v is the magnitude of the product of charged operands,
and c records their total binary length, counted with multiplicity. -/
def Executions (p : Program) (s n : Nat) (v c : Nat → Nat) :=
  ∀ i, s ≤ i → i < s+n → ∃ w D E,
    Runs p (init i) (answer i) w D E (c i) ∧ v i = D.natAbs * E.natAbs

private def factors (v : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 1
  | r+1 => factors v s r * v (s+r)

def total (c : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => total c s r + c (s+r)

private theorem factors_split (v : Nat → Nat) (s n m : Nat) :
    factors v s (n+m) = factors v s n * factors v (s+n) m := by
  induction m with
  | zero => simp [factors]
  | succ m ih =>
    rw [← Nat.add_assoc, factors,ih, factors]
    simp [Nat.add_assoc,Nat.mul_assoc]

private theorem factors_more (v : Nat → Nat) (s : Nat) {n m : Nat} (h : n ≤ m) :
    factors v s n ∣ factors v s m := by
  have eq := factors_split v s n (m-n)
  rw [show n+(m-n)=m by omega] at eq
  rw [eq]
  exact Nat.dvd_mul_right _ _

variable {r d : Nat} {v c : Nat → Nat}

private theorem Executions.price (all : Executions p s n v c) :
    0 < factors v s n ∧ factors v s n ≤ 2 ^ total c s n := by
  induction n with
  | zero => simp [factors,total]
  | succ n ih =>
    obtain ⟨_,_,_,run,eq⟩ := all (s+n) (by omega) (by omega)
    obtain ⟨a,b,h⟩ := run.cost
    have prev := ih (fun i lo hi => all i lo (by omega))
    rw [factors,eq,total,Nat.pow_add]
    exact ⟨Nat.mul_pos prev.1 (Nat.mul_pos (Int.natAbs_pos.mpr a) (Int.natAbs_pos.mpr b)),
      Nat.mul_le_mul prev.2 h⟩

private theorem Executions.pairs (all : Executions p s n v c) (only : p.tests true false)
    (endpt : s+n ≤ N) (space : d+r ≤ n) :
    lagFee (history N) s d r ∣ factors v s r * factors v (s+d) r := by
  induction r with
  | zero => simp [lagFee_zero]
  | succ r ih =>
    have prev := ih (by omega)
    rw [lagFee_step,history_bit (show s+r < N by omega),
      history_bit (show s+d+r < N by omega), factors, factors]
    rw [show factors v s r * v (s+r) * (factors v (s+d) r * v (s+d+r)) =
      factors v s r * factors v (s+d) r * (v (s+r) * v (s+d+r)) by ac_rfl]
    split
    · exact Nat.dvd_mul_right_of_dvd prev _
    rename_i diff
    obtain ⟨_,_,_,left,h⟩ := all (s+r) (by omega) (by omega)
    obtain ⟨_,_,_,right,g⟩ := all (s+d+r) (by omega) (by omega)
    have pay := left.crossing right only diff
    rw [show ((s+r:Nat):Int) - ((s+d+r:Nat):Int) = -(d:Int) by omega,
      Int.natAbs_neg,Int.natAbs_ofNat,← h,← g] at pay
    exact Nat.mul_dvd_mul prev (pay.elim (fun l => Nat.dvd_mul_right_of_dvd l _)
      (fun l => Nat.dvd_mul_left_of_dvd l _))

/-- For a lag at least half the interval length, all pairs of that
lag have disjoint endpoints. Lags may share factors, so combine their
individual divisibilities by lcm. -/
private theorem Executions.ledger_dvd (all : Executions p s n v c) (only : p.tests true false)
    (endpt : s+n ≤ N) (disjoint : r+r ≤ n) :
    ledger (history N) s n r ∣ factors v s n := by
  induction r with
  | zero => simp [ledger]
  | succ r ih =>
    rw [ledger]
    refine Nat.lcm_dvd (ih (by omega)) ?_
    let d := n-(r+1)
    have pair := all.pairs only endpt (d:=d) (r:=r+1) (by dsimp [d]; omega)
    have extra := Nat.mul_dvd_mul (factors_more v s (show r+1 ≤ d by dsimp [d]; omega))
      (Nat.dvd_refl (factors v (s+d) (r+1)))
    rw [← factors_split,show d+(r+1) = n by dsimp [d]; omega] at extra
    exact Nat.dvd_trans pair extra

/-- Aggregate bit lower bound over all runs, allowing arbitrary zero
tests along the way. No primality assumptions on the lags are used. -/
theorem Executions.lower (all : Executions p s n v c) (only : p.tests true false)
    (endpt : s+n ≤ N) (disjoint : r+r ≤ n)
    (large : 2^k < ledger (history N) s n r) : k < total c s n := by
  have ceiling := Nat.le_trans
    (Nat.le_of_dvd all.price.1 (all.ledger_dvd only endpt disjoint)) all.price.2
  exact Nat.lt_of_not_ge fun le => Nat.not_lt_of_ge
    (Nat.le_trans ceiling (Nat.pow_le_pow_right (by decide) le)) large

set_option exponentiation.threshold 250000 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem branch_audit :
    2^219715 < ledger (history 1024) 0 1024 512 ∧
    2^53704 < ledger (history 1024) 512 512 256 := by decide +kernel

/-- Aggregate charged binary lengths on the first 1,024 inputs. -/
theorem padded_zero (all : Executions p 0 1024 v c) (only : p.tests true false) :
    219716 ≤ total c 0 1024 :=
  all.lower only (N:=1024) (r:=512) (by decide) (by decide) branch_audit.1

/-- Aggregate charged binary lengths on canonical ten-bit inputs. -/
theorem canonical_zero (all : Executions p 512 512 v c) (only : p.tests true false) :
    53705 ≤ total c 512 512 :=
  all.lower only (N:=1024) (r:=256) (by decide) (by decide) branch_audit.2

end Rule30.PrizeDivisors
