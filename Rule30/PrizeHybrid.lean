import Rule30.PrizePolynomial
import Rule30.PrizeSuffix
import Rule30.PrizeRigidity
import Rule30.RawCounter

/-!
Hybrid prediction of a single Rule 30 center bit. Binary tests can route
an index to one of several rational formulas in the scalar index.
The test cost is the sum of their binary degrees on a path.

For a degree-d leaf indicator, the Reed–Muller minimum weight is 2^(n-d).
A small subcube on which the output has odd weight forces a nonconstant
leaf. This makes the scalar root-count obstruction apply to an entire
large set of indices, even when it is scattered throughout the prefix.
-/
namespace Rule30.PrizeHybrid
open RawCounter (parity parity_add parity_pair)
open Prize.Rigidity (tally)
open PrizePolynomial

abbrev Mask := Nat → Bool

def delta (n : Nat) (f : Mask) : Mask := fun i => f i ^^ f (2^n+i)

/-- Binary degree on indices below 2^n, with leading zeros allowed.
Splitting on the high bit gives f(x,b) = f(x,0) XOR (b AND delta(x)).
The coefficient of b must vanish for degree zero. -/
def BitDegree : Nat → Nat → Mask → Prop
  | 0, _, _ => True
  | n+1, d, f => BitDegree n d f ∧
      match d with
      | 0 => ∀ i < 2^n, f i = f (2^n+i)
      | d+1 => BitDegree n d (delta n f)

variable {n d e r : Nat} {p f g : Mask}

private theorem more : BitDegree (n+1) d f ↔
    BitDegree n d f ∧ (match d with
      | 0 => ∀ i < 2^n, f i = f (2^n+i)
      | j+1 => BitDegree n j (delta n f)) := by
  cases d <;> rfl

theorem BitDegree.restrict (h : BitDegree n d f) (le : r ≤ n) : BitDegree r d f := by
  induction n with
  | zero => rwa [show r=0 by omega]
  | succ n ih =>
    by_cases eq : r=n+1
    · rwa [eq]
    rw [more] at h
    exact ih h.1 (by omega)

theorem BitDegree.congr (h : BitDegree n d f) (same : ∀ i < 2^n, f i = g i) :
    BitDegree n d g := by
  induction n generalizing d f g with
  | zero => trivial
  | succ n ih =>
    rw [Nat.pow_succ] at same
    rw [more] at h ⊢
    refine ⟨ih h.1 (fun i hi => same i (by omega)),?_⟩
    cases d with
    | zero =>
      intro i hi
      rw [← same _ (by omega),← same _ (by omega)]
      exact h.2 i hi
    | succ d =>
      apply ih h.2
      intro i hi
      simp only [delta, same i (by omega), same (2^n+i) (by omega)]

theorem BitDegree.const (n d : Nat) (b : Bool) : BitDegree n d (fun _ => b) := by
  induction n generalizing d b with
  | zero => trivial
  | succ n ih =>
    rw [more]
    refine ⟨ih d b,?_⟩
    cases d with
    | zero => exact fun _ _ => rfl
    | succ d => exact (ih d false).congr (fun _ _ => by simp [delta])

theorem BitDegree.bit (n i : Nat) : BitDegree n 1 (fun t => t.testBit i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [more]
    refine ⟨ih,(BitDegree.const n 0 (decide (n = i))).congr ?_⟩
    intro t ht
    have eq := Nat.testBit_two_pow_mul_add 1 ht i
    rw [Nat.mul_one] at eq
    by_cases lt : i < n
    · simp [delta,eq,lt,show n ≠ i by omega]
    have off := Nat.testBit_lt_two_pow (i:=i)
      (Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega : n ≤ i)))
    simp only [delta,eq,if_neg lt,off,Bool.false_xor]
    rw [show 1 = 2^0 by decide,Nat.testBit_two_pow]
    exact decide_eq_decide.mpr (by omega)

theorem BitDegree.mono (h : BitDegree n d f) (le : d ≤ e) : BitDegree n e f := by
  induction n generalizing d e f with
  | zero => trivial
  | succ n ih =>
    rw [more] at h ⊢
    refine ⟨ih h.1 le,?_⟩
    cases e with
    | zero =>
      have eq : d=0 := by omega
      subst d
      exact h.2
    | succ e =>
      cases d with
      | zero =>
        apply (BitDegree.const n e false).congr
        intro i hi
        simp [delta,h.2 i hi]
      | succ d => exact ih h.2 (by omega)

theorem BitDegree.add (a : BitDegree n d f) (b : BitDegree n d g) :
    BitDegree n d (fun t => f t ^^ g t) := by
  induction n generalizing d f g with
  | zero => trivial
  | succ n ih =>
    rw [more] at a b ⊢
    refine ⟨ih a.1 b.1,?_⟩
    cases d with
    | zero =>
      intro i hi
      rw [a.2 i hi,b.2 i hi]
    | succ d =>
      apply (ih a.2 b.2).congr
      intro i _
      simp only [delta]
      exact (show ∀ w x y z : Bool, ((w ^^ x) ^^ (y ^^ z)) = ((w ^^ y) ^^ (x ^^ z))
        by decide) _ _ _ _

theorem BitDegree.mul (a : BitDegree n d f) (b : BitDegree n e g) :
    BitDegree n (d+e) (fun t => f t && g t) := by
  induction n generalizing d e f g with
  | zero => trivial
  | succ n ih =>
    rw [more] at a b ⊢
    refine ⟨ih a.1 b.1,?_⟩
    cases d with
    | zero =>
      cases e with
      | zero =>
        intro i hi
        rw [a.2 i hi,b.2 i hi]
      | succ e =>
        rw [Nat.zero_add]
        apply ((ih a.1 b.2).mono (e:=e) (by omega)).congr
        intro i hi
        simp only [delta, a.2 i hi]
        exact (show ∀ w x y : Bool, (w && (x ^^ y)) = ((w && x) ^^ (w && y))
          by decide) _ _ _
    | succ d =>
      cases e with
      | zero =>
        apply (ih a.2 b.1).congr
        intro i hi
        simp only [delta,b.2 i hi]
        exact (show ∀ w x y : Bool, ((w ^^ x) && y) = ((w && y) ^^ (x && y))
          by decide) _ _ _
      | succ e =>
        have h := ((ih a.2 b.1).mono (e := d+1+e) (by omega)).add
          ((ih a.1 b.2).add ((ih a.2 b.2).mono (by omega)))
        apply h.congr
        intro i _
        simp only [delta]
        exact (show ∀ w x y z : Bool,
          (((w ^^ x) && y) ^^ ((w && (y ^^ z)) ^^ ((w ^^ x) && (y ^^ z)))) =
          ((w && y) ^^ (x && z)) by decide) _ _ _ _

theorem BitDegree.neg (h : BitDegree n d f) : BitDegree n d (fun t => !f t) :=
  (h.add (BitDegree.const n d true)).congr (fun i _ => by cases f i <;> rfl)

theorem BitDegree.branch (test : BitDegree n e p) (left : BitDegree n d f)
    (right : BitDegree n d g) : BitDegree n (e+d) (fun t => if p t then f t else g t) :=
  ((test.mul left).add (test.neg.mul right)).congr
    (fun t _ => by cases p t <;> simp)

theorem odd_degree (odd : parity f (2^n) = true) (h : BitDegree n d f) : n ≤ d := by
  induction n generalizing d f with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_two, parity_add, parity_pair] at odd
    rw [more] at h
    cases d with
    | zero =>
      have clear (k : Nat) (le : k ≤ 2^n) : parity (delta n f) k = false := by
        induction k with
        | zero => rfl
        | succ k hk => simp [parity, hk (by omega), delta, h.2 k (by omega)]
      exact False.elim (Bool.false_ne_true ((clear _ (Nat.le_refl _)).symm.trans odd))
    | succ d => exact Nat.succ_le_succ (ih odd h.2)

open PrizeLinear

/-- Fold equal halves of the packed trace by XOR, one input bit per round. -/
def foldParity : Nat → Nat → Bool
  | 0, v => v.testBit 0
  | n+1, v => foldParity n (v ^^^ (v >>> 2^n))

theorem packed_parity {n v : Nat} {f : Mask} (eq : ∀ i < 2^n, v.testBit i = f i) :
    parity f (2^n) = foldParity n v := by
  induction n generalizing v f with
  | zero => simp [parity,foldParity,eq 0 (by decide)]
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two,parity_add,parity_pair,foldParity]
    apply ih
    intro i hi
    rw [Nat.pow_succ] at eq
    rw [Nat.testBit_xor,Nat.testBit_shiftRight,eq _ (by omega),eq _ (by omega)]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 200000 in
/-- Every sample from tick 0 through tick 32767 contributes to this parity. -/
theorem odd_center : parity center (2^15) = true := by
  rw [packed_parity (v := history (2^15)) (fun _ hi => history_bit hi)]
  rw [show history (2^15) = trace 32768 1 1 0 from (trace_ok 32768 0).symm]
  decide +kernel

/-! ## Minimum support and routing -/

private theorem tally_add (u : Mask) (a b : Nat) :
    tally u (a+b) = tally u a + tally (fun i => u (a+i)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc,tally,tally,ih,Nat.add_assoc]

private theorem tally_congr (eq : ∀ t < n, f t = g t) : tally f n = tally g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,eq n (by omega),ih (fun t ht => eq t (by omega))]

private theorem tally_xor (f g : Mask) (k : Nat) :
    tally (fun t => f t ^^ g t) k ≤ tally f k + tally g k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [tally,tally,tally]
    cases f k <;> cases g k <;> simp <;> omega

/-- Reed–Muller minimum weight. A nonempty degree-d mask on n bits
selects at least 2^(n-d) distinct indices. -/
theorem BitDegree.minimum (h : BitDegree n d p) (live : ∃ i < 2^n, p i = true) :
    2^(n-d) ≤ tally p (2^n) := by
  induction n generalizing d p with
  | zero =>
    obtain ⟨i,lt,on⟩ := live
    have eq : i=0 := by simp at lt; omega
    subst i
    simp [tally,on]
  | succ n ih =>
    rw [more] at h
    rw [Nat.pow_succ,Nat.mul_two,tally_add]
    by_cases same : ∀ i < 2^n, p i = p (2^n+i)
    · have early : ∃ i < 2^n, p i = true := by
        obtain ⟨i,lt,on⟩ := live
        rw [Nat.pow_succ] at lt
        by_cases small : i < 2^n
        · exact ⟨i,small,on⟩
        refine ⟨i-2^n,by omega,?_⟩
        rw [same _ (by omega),Nat.add_sub_of_le (by omega),on]
      have eq := tally_congr (f:=p) (g:=fun i => p (2^n+i)) same
      have low := ih h.1 early
      have bound := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show n+1-d ≤ n-d+1 by omega)
      rw [Nat.pow_succ] at bound
      omega
    · cases d with
      | zero => exact False.elim (same h.2)
      | succ d =>
        have on : ∃ i < 2^n, delta n p i = true := by
          apply Classical.byContradiction
          intro none
          apply same
          intro i hi
          have off : delta n p i ≠ true := fun hit => none ⟨i,hi,hit⟩
          unfold delta at off
          exact (show ∀ a b : Bool, (a ^^ b) ≠ true → a = b by decide) _ _ off
        rw [show n+1-(d+1)=n-d by omega]
        exact Nat.le_trans (ih h.2 on) (tally_xor p (fun i => p (2^n+i)) _)

/-- An odd number of positive labels inside a mask of smaller degree
forces the mask to contain both labels on that subcube. -/
theorem mixed (h : BitDegree n d p) (small : d < r) (le : r ≤ n)
    (odd : parity (fun t => p t && f t) (2^r) = true) (b : Bool) :
    ∃ i < 2^r, p i = true ∧ f i = b := by
  apply Classical.byContradiction
  intro absent
  have mask : BitDegree r d (fun t => p t && f t) := by
    cases b with
    | false =>
      apply (h.restrict le).congr
      intro i hi
      have rule : p i = true → f i ≠ false := fun yes off => absent ⟨i,hi,yes,off⟩
      cases hp : p i <;> cases hf : f i <;> simp_all
    | true =>
      apply (BitDegree.const r d false).congr
      intro i hi
      have rule : p i = true → f i ≠ true := fun yes on => absent ⟨i,hi,yes,on⟩
      cases hp : p i <;> cases hf : f i <;> simp_all
  exact Nat.not_lt_of_ge (odd_degree odd mask) small

private theorem capacity {N k : Nat} {u v : Nat → Int}
    (form : Fraction u v k)
    (fit : ∀ t < N, p t = true → v t ≠ 0 ∧ u t = if f t then v t else 0)
    (both : ∀ b : Bool, ∃ i < N, p i = true ∧ f i = b) : tally p N ≤ 2*k := by
  obtain ⟨hu,hv⟩ := form.bounds
  obtain ⟨a,ha,pa,fa⟩ := both false
  obtain ⟨b,hb,pb,fb⟩ := both true
  have lo := fit a ha pa
  have hi := fit b hb pb
  simp only [fa,Bool.false_eq_true,if_false] at lo
  simp only [fb,if_true] at hi
  let low := fun t => p t && !f t
  let high := fun t => p t && f t
  have zero : tally low N ≤ k := by
    apply hu.count_mask (y:=0) ⟨b,by rw [hi.2];exact hi.1⟩
    intro i lt on
    simp only [low,Bool.and_eq_true,Bool.not_eq_true'] at on
    simp [(fit i lt on.1).2,on.2]
  have one : tally high N ≤ k := by
    apply (hu.add (hv.scale (-1))).count_mask (y:=0)
    · exact ⟨a,by simp [lo.2,lo.1]⟩
    intro i lt on
    simp only [high,Bool.and_eq_true] at on
    simp [(fit i lt on.1).2,on.2]
    omega
  have total (j) : tally p j = tally low j + tally high j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [tally,tally,tally,ih]
      cases a : p j <;> cases b : f j <;> simp [low,high,a,b] <;> omega
  have := total N
  omega

/-- On the selected inputs, compute f by tests of path degree at most q
and an exact rational formula with at most D time leaves at the end.
A test can depend on the whole binary index. Branches are adaptive. -/
inductive Routed (n D : Nat) (f : Mask) : Mask → Nat → Prop
  | leaf {p : Mask} {u v k q} (form : Fraction u v k) (cost : k ≤ D)
      (fit : ∀ t < 2^n, p t = true → v t ≠ 0 ∧ u t = if f t then v t else 0) :
      Routed n D f p q
  | branch {p test : Mask} {e q} (degree : BitDegree n e test)
      (yes : Routed n D f (fun t => p t && test t) q)
      (no : Routed n D f (fun t => p t && !test t) q) :
      Routed n D f p (e+q)

variable {D q : Nat}

/-- Below the minimum-weight threshold every reachable arithmetic leaf
is constant. The selected output then has small binary degree as well. -/
theorem Routed.collapse (tree : Routed n D f p q)
    (h : BitDegree n d p) (small : 2*D < 2^(n-(d+q))) :
    BitDegree n (d+q) (fun t => p t && f t) := by
  induction tree generalizing d with
  | @leaf p u v k q form cost fit =>
    have flat : ∃ b : Bool, ∀ i < 2^n, p i = true → f i = b := by
      apply Classical.byContradiction
      intro varies
      have both (b : Bool) : ∃ i < 2^n, p i = true ∧ f i = b := by
        apply Classical.byContradiction
        intro absent
        apply varies
        refine ⟨!b, ?_⟩
        intro i hi on
        have ne : f i ≠ b := fun eq => absent ⟨i,hi,on,eq⟩
        exact (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ ne
      obtain ⟨i,lt,yes,_⟩ := both true
      have size := (h.mono (show d ≤ d+q by omega)).minimum ⟨i,lt,yes⟩
      have := capacity form fit both
      omega
    obtain ⟨b,eq⟩ := flat
    apply (h.mul (BitDegree.const n q b)).congr
    intro i hi
    cases hp : p i with
    | false => rfl
    | true => rw [eq i hi hp]
  | @branch p test e q degree yes no left right =>
    rw [← Nat.add_assoc] at small ⊢
    apply ((left (h.mul degree) small).add (right (h.mul degree.neg) small)).congr
    intro t _
    cases ht : test t <;> simp [ht]

/-- Tests may use arbitrary Boolean polynomials and are charged only by
degree. Thus a low-degree output itself can be the sole test. -/
theorem small_iff (small : 2*D < 2^(n-q)) :
    Routed n D f (fun _ => true) q ↔ BitDegree n q f := by
  constructor
  · intro tree
    simpa using tree.collapse (BitDegree.const n 0 true) (by simpa using small)
  · intro degree
    refine Routed.branch (q:=0) degree ?_ ?_
    · apply Routed.leaf (Fraction.constant 1) (Nat.zero_le D)
      intro t _ on
      simp at on
      simp [on]
    · apply Routed.leaf (Fraction.constant 0) (Nat.zero_le D)
      intro t _ on
      simp at on
      simp [on]

/-- A mask with odd positive weight rules out collapse to lower degree. -/
theorem Routed.lower (tree : Routed n D f p q)
    (h : BitDegree n d p) (budget : d+q < r) (le : r ≤ n)
    (odd : parity (fun t => p t && f t) (2^r) = true) :
    2^(n-(d+q)) ≤ 2*D := by
  apply Nat.le_of_not_gt
  intro small
  have := odd_degree odd ((tree.collapse h small).restrict le)
  omega

theorem hybrid_bound (tree : Routed n D f (fun _ => true) q)
    (odd : parity f (2^r) = true) (small : q < r) (le : r ≤ n) :
    2^(n-q) ≤ 2*D := by
  simpa using tree.lower (BitDegree.const n 0 true) (by omega : 0+q < r) le (by simpa using odd)

/-- At most fourteen adaptive parity queries still leave a linear
lower bound in the size of the prefix for the arithmetic tree. -/
theorem center_bound (tree : Routed n D center (fun _ => true) q)
    (small : q < 15) (le : 15 ≤ n) : 2^(n-q) ≤ 2*D :=
  hybrid_bound tree odd_center small le

end Rule30.PrizeHybrid
