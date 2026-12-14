import Rule30.Carrier
import Rule30.Cascade

/-!
At the left edge of any seed with a leftmost 1, there are moving
columns whose bits flip every 1, 2, 4, ... ticks. The proof constructs
their coordinates by finite search. Positions are measured from the
leftmost 1, which starts at coordinate zero.
-/
namespace Rule30.Clock
open Carrier

structure Root (x : Row) : Prop where
  blank : ∀ i < 0, x i = false
  high : x 0 = true

variable {x : Row} {p s t : Nat} {i j : Int}

theorem Root.after (h : Root x) (t : Nat) : Root (ray x t) := by
  induction t with
  | zero => rwa [show ray x 0 = x by funext i; simp [ray, run]]
  | succ t ih =>
    constructor
    · intro k hk
      rw [advance, ih.blank _ (by omega), ih.blank _ (by omega), ih.blank _ hk]
      rfl
    · rw [advance, ih.blank _ (by decide), ih.blank _ (by decide), ih.high]
      rfl

/-- The half-line through i repeats p ticks after time s. -/
def Returns (x : Row) (i : Int) (s p : Nat) := Agree i (ray x (s+p)) (ray x s)

theorem Returns.later (h : Returns x i s p) (ht : s ≤ t) : Returns x i t p := by
  have eq := Agree.after h (t-s)
  rwa [← add, ← add, show s+p+(t-s) = t+p by omega, Nat.add_sub_of_le ht] at eq

theorem Returns.times (h : Returns x i s p) (k : Nat) : Returns x i s (p*k) := by
  induction k with
  | zero => intro j _; simp
  | succ k ih =>
    intro j hj
    rw [Nat.mul_succ, ← Nat.add_assoc, h.later (Nat.le_add_right s (p*k)) j hj, ih j hj]

theorem Returns.narrow (h : Returns x i s p) (le : j ≤ i) : Returns x j s p :=
  fun k hk => h k (by omega)

theorem Returns.extend (h : Returns x i s p)
    (eq : ray x (s+p) (i+1) = ray x s (i+1)) : Returns x (i+1) s p := by
  intro j hj
  by_cases e : j = i+1
  · rwa [e]
  exact h j (by omega)

private def PairEq (x : Row) (i j : Int) :=
  ∀ t, ray x t (i-2) = ray x t (j-2) ∧ ray x t (i-1) = ray x t (j-1)

/-- Two complete neighboring traces determine the trace on their left. -/
private theorem retreat (e : PairEq x i j) : PairEq x (i-1) (j-1) := by
  intro t
  have eq := (e (t+1)).2
  rw [advance, advance, show i-1-1 = i-2 by omega, show j-1-1 = j-2 by omega,
    (e t).1, (e t).2, localRule, localRule, Bool.xor_left_inj] at eq
  exact ⟨eq, by rw [show i-1-1 = i-2 by omega, show j-1-1 = j-2 by omega, (e t).1]⟩

private theorem distinct (h : Root x) {a b : Nat} (lt : a < b) :
    ¬ PairEq x a b := by
  intro eq
  have back (n : Nat) : PairEq x (a-n) (b-n) := by
    induction n with
    | zero => simpa using eq
    | succ n ih =>
      rw [show (a:Int)-↑(n+1) = (a:Int)-n-1 by omega, show (b:Int)-↑(n+1) = (b:Int)-n-1 by omega]
      exact retreat ih
  have bad := (back (b-1) 0).2
  simp only [ray, run, Int.ofNat_zero, Int.sub_zero] at bad
  rw [h.blank _ (by omega), show (b:Int)-↑(b-1)-1 = 0 by omega, h.high] at bad
  contradiction

def bound (p : Nat) := 2^(2*p)

private def key (x : Row) (p a : Nat) : Nat :=
  Plan.Packed.pack (fun k => if k < p then ray x k (a-2 : Int)
    else ray x (k-p) (a-1 : Int)) (2*p)

/-- A p-periodic half-line would have too many distinct neighboring
pairs of p-bit traces. This holds even after any transient. -/
theorem Root.no_return (h : Root x) (hp : 0 < p) (s : Nat) :
    ¬ Returns x (bound p) s p := by
  intro rep
  let y := ray x s
  have periodic (t : Nat) (k : Int) (hk : k ≤ bound p) :
      ray y (t+p) k = ray y t k := by
    unfold y
    rw [← add, ← add, ← Nat.add_assoc]
    exact rep.later (Nat.le_add_right s t) k hk
  obtain ⟨a, b, lt, hb, eq⟩ := Cascade.duplicate (bound p) (key y p)
    (fun _ => Plan.Packed.pack_lt _ _)
  apply distinct (h.after s) lt
  change PairEq y a b
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t < p
    · have lo := congrArg (fun v => Nat.testBit v t) eq
      have hi := congrArg (fun v => Nat.testBit v (t+p)) eq
      simp [key, Plan.Packed.pack_bit, small, show t < 2*p by omega,
        show t+p < 2*p by omega, show ¬ t+p < p by omega] at lo hi
      exact ⟨lo, hi⟩
    · have back := ih (t-p) (by omega)
      rw [show t = t-p+p by omega, periodic _ _ (by omega), periodic _ _ (by omega),
        periodic _ _ (by omega), periodic _ _ (by omega)]
      exact back

private theorem collapse (a b c : Bool) (h : c ≠ b) (k : b ≠ a) : c = a := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

/-- Once the preceding prefix repeats, the return map on one extra bit
is a function on two states. A failure to settle after one more period
forces a permanent flip. -/
private theorem oscillate (h : Returns x i s p) (hp : 0 < p)
    (ne : ray x (s+p+p) (i+1) ≠ ray x (s+p) (i+1)) :
    Returns x (i+1) s (p+p) ∧ ∀ t ≥ s, ray x (t+p) (i+1) = !ray x t (i+1) := by
  have first : ray x (s+p) (i+1) ≠ ray x s (i+1) :=
    fun eq => ne ((h.extend eq).later (Nat.le_add_right s p) _ (Int.le_refl _))
  have h2 : Returns x (i+1) s (p+p) := by
    apply Returns.extend
    · simpa [Nat.mul_two] using h.times 2
    · rw [← Nat.add_assoc]
      exact collapse _ _ _ ne first
  refine ⟨h2, ?_⟩
  intro t ht
  apply (show ∀ a b : Bool, a ≠ b → a = !b by decide)
  intro same
  have settled := (h.later ht).extend same
  have large : t ≤ s+(p+p)*t := by
    have := Nat.mul_le_mul_right t (show 1 ≤ p+p by omega)
    omega
  have eq := settled.later large (i+1) (Int.le_refl _)
  rw [show s+(p+p)*t+p = s+p+(p+p)*t by omega,
      ((h2.later (Nat.le_add_right s p)).times t) _ (Int.le_refl _),
      (h2.times t) _ (Int.le_refl _)] at eq
  exact first eq

structure Tap (x : Row) (p j : Nat) : Prop where
  pos : 0 < j
  le : j ≤ bound p
  prior : Returns x (j-1 : Int) ((j-1)*p) p
  cycle : Returns x j ((j-1)*p) (p+p)
  flip : ∀ t ≥ (j-1)*p, ray x (t+p) j = !ray x t j

/-- Search for the first extra bit that still fails to return after
the preceding prefix has had an additional cycle to settle. -/
def seek (read : Nat → Nat → Bool) (p i : Nat) : Nat → Nat
  | 0 => i
  | n+1 =>
    if read ((i+1)*p+p) (i+1) = read ((i+1)*p) (i+1) then
      seek read p (i+1) n
    else i+1

theorem locate (h : Root x) (hp : 0 < p) {read : Nat → Nat → Bool}
    (correct : ∀ t k, read t k = ray x t k)
    (i n : Nat) (fuel : i+n = bound p) (prev : Returns x i (i*p) p) :
    Tap x p (seek read p i n) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at fuel
    subst i
    exact False.elim (h.no_return hp _ prev)
  | succ n ih =>
    rw [seek, correct, correct]
    split
    · rename_i eq
      apply ih (i+1) (by omega)
      rw [Int.natCast_succ] at eq ⊢
      exact (prev.later (Nat.mul_le_mul_right p (Nat.le_succ i))).extend eq
    · rename_i ne
      rw [Nat.succ_mul, Int.natCast_succ] at ne
      obtain ⟨both, flip⟩ := oscillate prev hp ne
      exact ⟨by omega, by omega, by simpa using prev, by simpa using both, by simpa using flip⟩

theorem Root.initial (h : Root x) (p : Nat) : Returns x 0 (0*p) p := by
  intro j hj
  by_cases eq : j = 0
  · rw [eq, (h.after _).high, (h.after _).high]
  rw [(h.after _).blank _ (by omega), (h.after _).blank _ (by omega)]

/-- Every rooted row has a bit that complements under a shift of p ticks.
The same coordinate can serve different p, e.g. 1 and 3. -/
theorem Root.clocks (h : Root x) (hp : 0 < p) : ∃ j, Tap x p j := by
  exact ⟨_, locate h hp (fun t k => sample_eq x t k) 0 (bound p)
    (Nat.zero_add _) (h.initial p)⟩

variable {k l q : Nat}

/-- The predecessor must remain zero. A single 1 there would erase
the difference between two phases and make future toggling impossible. -/
theorem Tap.guard (h : Tap x p k) (ht : (k-1)*p ≤ t) :
    ray x t (k-1 : Int) = false := by
  by_cases z : ray x t (k-1 : Int) = false
  · exact z
  have high : ray x t (k-1 : Int) = true := by simpa using z
  have bad := h.flip (t+1) (by omega)
  rw [show t+1+p = t+p+1 by omega, advance, advance,
      (h.prior.later ht) _ (by omega), (h.prior.later ht) _ (Int.le_refl _), high] at bad
  simp [localRule] at bad

/-- A tap for a multiple of 2p must lie strictly after any tap for p. -/
theorem Tap.before (a : Tap x p k) (b : Tap x q l) (d : p+p ∣ q) : k < l := by
  apply Nat.lt_of_not_ge
  intro le
  let t := max ((k-1)*p) ((l-1)*q)
  have rep : Returns x k t q := by
    obtain ⟨m, eq⟩ := d
    exact eq ▸ (a.cycle.later (Nat.le_max_left ..)).times m
  have bad := b.flip t (Nat.le_max_right ..)
  rw [rep _ (by omega)] at bad
  simp at bad

/-- A prefix which ever repeats after p ticks excludes every tap
for that delay, even if the repetition starts after a long transient. -/
theorem Tap.outside (h : Tap x p k) (r : Returns x i s p) : i < k := by
  let t := max ((k-1)*p) s
  have flip := h.flip t (Nat.le_max_left ..)
  apply Int.lt_of_not_ge
  intro le
  rw [r.later (show s ≤ t from Nat.le_max_right ..) _ le] at flip
  simp at flip

/-- Accelerated search certificate. If j is the first difference
of phases p apart at time s and remains different after p more ticks,
it must be exactly the coordinate returned by the bounded search.
Equality of the prefix at the first tick already suffices. -/
theorem Tap.found (h : Tap x p k) (hp : 0 < p) (r : Returns x (l-1 : Int) s p)
    (ne : ray x (s+p+p) l ≠ ray x (s+p) l) : k = l := by
  have le := h.outside r
  have rev : k ≤ l := by
    apply Nat.le_of_not_lt
    intro lt
    have test := oscillate r hp (by rw [Int.sub_add_cancel]; exact ne)
    let t := max ((k-1)*p) s
    have flip := test.2 t (Nat.le_max_right ..)
    rw [Int.sub_add_cancel, h.prior.later (show (k-1)*p ≤ t from Nat.le_max_left ..)
      _ (by omega)] at flip
    simp at flip
  omega

end Rule30.Clock
