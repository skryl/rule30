import Rule30.PrizeWindows
import Rule30.PrizeRigidity

/-!
A restricted model for the third Rule 30 prize problem. A formula sees
the numerical time index as one scalar, with no access to individual bits
or comparisons. Its numerator uses integer arithmetic. Allowing two
different integer output labels permits a common denominator. A second
model permits arbitrary divisions for exact computation.

The exact bound uses the number of roots of each output equation.
The final theorem locates an interior jump for the separate real
approximation argument in PRIZE_POLYNOMIAL.md.
-/

namespace Rule30.PrizePolynomial
open Center
open Prize.Rigidity (tally)

/-- Degree bound by repeated division of f(t) - f(a) by t - a. -/
def DegreeLE : Nat → (Nat → Int) → Prop
  | 0, f => ∀ u v, f u = f v
  | d+1, f => ∀ a : Nat, ∃ g, DegreeLE d g ∧
      ∀ t : Nat, f t - f a = ((t : Int) - a) * g t

variable {f g : Nat → Int} {d e n : Nat} {y : Int} {v : Bool}

theorem constant (d : Nat) (c : Int) : DegreeLE d (fun _ => c) := by
  induction d generalizing c with
  | zero => exact fun _ _ => rfl
  | succ d ih => exact fun _ => ⟨_,ih 0,fun _ => by simp⟩

theorem DegreeLE.mono (h : DegreeLE d f) (le : d ≤ e) : DegreeLE e f := by
  induction e generalizing d f with
  | zero => exact (show d = 0 by omega) ▸ h
  | succ e ih =>
    intro a
    cases d with
    | zero =>
      refine ⟨_,constant e 0,?_⟩
      intro t
      rw [h t a]
      simp
    | succ d =>
      obtain ⟨q,deg,eq⟩ := h a
      exact ⟨q,ih deg (by omega),eq⟩

theorem DegreeLE.add (hf : DegreeLE d f) (hg : DegreeLE d g) :
    DegreeLE d (fun t => f t + g t) := by
  induction d generalizing f g with
  | zero =>
    intro u v
    change f u + g u = f v + g v
    rw [hf u v, hg u v]
  | succ d ih =>
    intro a
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := hg a
    refine ⟨_,ih hp hq,?_⟩
    intro t
    dsimp only
    rw [Int.mul_add, ← ep, ← eq]
    omega

theorem DegreeLE.scale (hf : DegreeLE d f) (c : Int) :
    DegreeLE d (fun t => c * f t) := by
  induction d generalizing f with
  | zero => exact fun u v => congrArg (c * ·) (hf u v)
  | succ d ih =>
    intro a
    obtain ⟨p,hp,eq⟩ := hf a
    refine ⟨_,ih hp,?_⟩
    intro t
    rw [← Int.mul_sub, eq, ← Int.mul_assoc, Int.mul_comm c, Int.mul_assoc]

theorem DegreeLE.mul (hf : DegreeLE d f) (hg : DegreeLE e g) :
    DegreeLE (d+e) (fun t => f t * g t) := by
  induction d generalizing f with
  | zero =>
    rw [Nat.zero_add]
    have same : f = fun _ => f 0 := funext fun t => hf t 0
    rw [same]
    exact hg.scale _
  | succ d ih =>
    cases e with
    | zero =>
      have same : (fun t => f t * g t) = fun t => g 0 * f t := by
        funext t
        rw [hg t 0,Int.mul_comm]
      rw [same]
      exact hf.scale _
    | succ e =>
      rw [show d+1+(e+1) = d+(e+1)+1 by omega]
      intro a
      obtain ⟨p,hp,ep⟩ := hf a
      obtain ⟨q,hq,eq⟩ := hg a
      refine ⟨_,(ih hp).add ((hq.scale (f a)).mono (by omega)),?_⟩
      intro t
      dsimp only
      rw [Int.mul_add, ← Int.mul_assoc, ← ep,
        ← Int.mul_assoc, Int.mul_comm _ (f a), Int.mul_assoc (f a), ← eq,
        Int.sub_mul, Int.mul_sub]
      omega

/-- Every selected index is a root of f(t) - y.
The nonzero witness excludes the case of an identically zero difference. -/
theorem DegreeLE.count_mask {mask : Nat → Bool} (hf : DegreeLE d f) (nz : ∃ t, f t ≠ y)
    (hit : ∀ t < n, mask t = true → f t = y) :
    tally mask n ≤ d := by
  induction n generalizing f d y with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally]
    by_cases h : mask n = true
    · have root := hit n (by omega) h
      obtain ⟨t,ne⟩ := nz
      cases d with
      | zero => exact False.elim (ne ((hf t n).trans root))
      | succ d =>
        obtain ⟨q,hq,eq⟩ := hf n
        have live : q t ≠ 0 := by
          intro off
          have bad := eq t
          rw [root, off, Int.mul_zero] at bad
          omega
        have prior : ∀ k < n, mask k = true → q k = 0 := by
          intro k hk on
          have same := eq k
          rw [root, hit k (by omega) on, Int.sub_self] at same
          exact (Int.mul_eq_zero.mp same.symm).resolve_left (by omega)
        rw [h, Bool.toNat_true]
        exact Nat.succ_le_succ (ih hq ⟨t,live⟩ prior)
    · rw [Bool.eq_false_iff.mpr h, Bool.toNat_false]
      exact ih hf nz (fun k hk => hit k (by omega))

/-- Specialize root counting to the indices with the chosen center bit. -/
theorem DegreeLE.count (hf : DegreeLE d f) (nz : ∃ t, f t ≠ y)
    (hit : ∀ t < n, run Counter.one t 0 = v → f t = y) :
    weight Counter.one 0 v 0 n ≤ d := by
  have same (k : Nat) : weight Counter.one 0 v 0 k =
      tally (fun t => decide (run Counter.one t 0 = v)) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [weight,tally,Nat.zero_add,ih]
  rw [same]
  exact hf.count_mask nz fun t ht yes => hit t ht (of_decide_eq_true yes)

/-- The formula may choose its own two distinct integer output labels. -/
def Exact (n : Nat) (f : Nat → Int) :=
  ∃ label : Bool → Int, label false ≠ label true ∧
    ∀ t < n, f t = label (run Counter.one t 0)

/-- Both labels occur in the first three samples (110). -/
theorem DegreeLE.frequency (hf : DegreeLE d f) (fit : Exact n f)
    (len : 3 ≤ n) (v : Bool) : weight Counter.one 0 v 0 n ≤ d := by
  obtain ⟨label,ne,values⟩ := fit
  apply hf.count (y := label v)
  · cases v with
    | false =>
      refine ⟨0,?_⟩
      rw [values _ (by omega), show run Counter.one 0 0 = true by decide]
      exact Ne.symm ne
    | true =>
      refine ⟨2,?_⟩
      rw [values _ (by omega), show run Counter.one 2 0 = false by decide]
      exact ne
  · intro t lt bit
    rw [values t lt, bit]

private theorem total (k : Nat) :
    weight Counter.one 0 true 0 k + weight Counter.one 0 false 0 k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [weight,weight]
    cases run Counter.one (0+k) 0 <;> simp <;> omega

theorem DegreeLE.lower (hf : DegreeLE d f) (fit : Exact n f) (len : 3 ≤ n) :
    n ≤ 2*d := by
  have := hf.frequency fit len false
  have := hf.frequency fit len true
  have := total n
  omega

/-- An integer arithmetic formula with a single scalar variable. -/
inductive Formula where
  | constant (z : Int)
  | time
  | add (p q : Formula)
  | mul (p q : Formula)

namespace Formula

def eval : Formula → Nat → Int
  | .constant z, _ => z
  | .time, t => t
  | .add p q, t => p.eval t + q.eval t
  | .mul p q, t => p.eval t * q.eval t

def degree : Formula → Nat
  | .constant _ => 0
  | .time => 1
  | .add p q => max p.degree q.degree
  | .mul p q => p.degree + q.degree

def occurrences : Formula → Nat
  | .constant _ => 0
  | .time => 1
  | .add p q | .mul p q => p.occurrences + q.occurrences

def mulDepth : Formula → Nat
  | .constant _ | .time => 0
  | .add p q => max p.mulDepth q.mulDepth
  | .mul p q => max p.mulDepth q.mulDepth + 1

theorem degree_bound (p : Formula) : DegreeLE p.degree p.eval := by
  induction p with
  | constant z => exact PrizePolynomial.constant 0 z
  | time => exact fun _ => ⟨_,PrizePolynomial.constant 0 1,fun _ => by simp [eval]⟩
  | add p q hp hq => exact (hp.mono (Nat.le_max_left ..)).add (hq.mono (Nat.le_max_right ..))
  | mul p q hp hq => exact hp.mul hq

theorem limits (p : Formula) :
    p.degree ≤ p.occurrences ∧ p.degree ≤ 2^p.mulDepth := by
  induction p with
  | constant z | time => simp [degree, occurrences, mulDepth]
  | add p q hp hq | mul p q hp hq =>
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left p.mulDepth q.mulDepth)
    have g := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right p.mulDepth q.mulDepth)
    simp only [degree, occurrences, mulDepth, Nat.pow_succ]
    omega

/-- An exact formula needs at least n/2 occurrences of the time input.
Unfolding a shared circuit preserves multiplicative depth and can duplicate leaves. -/
theorem lower {p : Formula} (fit : Exact n p.eval) (len : 3 ≤ n) :
    n ≤ 2*p.occurrences ∧ n ≤ 2^(p.mulDepth+1) := by
  have := p.degree_bound.lower fit len
  have := p.limits
  rw [Nat.pow_succ]
  omega

end Formula

/-- A rational arithmetic tree with numerator f, denominator g and d time
leaves. A quotient uses multiplication and reciprocal. We only require the
final denominator to be nonzero, so ordinary well-defined formulas qualify. -/
inductive Fraction : (Nat → Int) → (Nat → Int) → Nat → Prop
  | constant (z : Int) : Fraction (fun _ => z) (fun _ => 1) 0
  | time : Fraction (fun t => t) (fun _ => 1) 1
  | add {p q r s d e} : Fraction p q d → Fraction r s e →
      Fraction (fun t => p t * s t + q t * r t) (fun t => q t * s t) (d+e)
  | mul {p q r s d e} : Fraction p q d → Fraction r s e →
      Fraction (fun t => p t * r t) (fun t => q t * s t) (d+e)
  | inv {p q d} : Fraction p q d → Fraction q p d

theorem Fraction.bounds (h : Fraction f g d) : DegreeLE d f ∧ DegreeLE d g := by
  induction h with
  | constant z => exact ⟨PrizePolynomial.constant .., PrizePolynomial.constant ..⟩
  | time => exact ⟨Formula.time.degree_bound, PrizePolynomial.constant ..⟩
  | add _ _ a b => exact ⟨(a.1.mul b.2).add (a.2.mul b.1), a.2.mul b.2⟩
  | mul _ _ a b => exact ⟨a.1.mul b.1, a.2.mul b.2⟩
  | inv _ a => exact a.symm

/-- Evaluate f/g exactly as 0 or 1 on the entire prefix. -/
theorem Fraction.lower (h : Fraction f g d) (len : 3 ≤ n)
    (fit : ∀ t < n, g t ≠ 0 ∧ f t = if run Counter.one t 0 then g t else 0) :
    n ≤ 2*d := by
  obtain ⟨hf,hg⟩ := h.bounds
  have start := fit 0 (by omega)
  have third := fit 2 (by omega)
  rw [show run Counter.one 0 0 = true by decide, if_pos rfl] at start
  rw [show run Counter.one 2 0 = false by decide, if_neg (by decide)] at third
  have low : weight Counter.one 0 false 0 n ≤ d := by
    apply hf.count (y := 0) ⟨0,by rw [start.2];exact start.1⟩
    intro t ht bit
    rw [(fit t ht).2, bit, if_neg (by decide)]
  have high : weight Counter.one 0 true 0 n ≤ d := by
    apply (hf.add (hg.scale (-1))).count (y := 0)
    · exact ⟨2, by simp [third.2, third.1]⟩
    · intro t ht bit
      simp [(fit t ht).2, bit]
      omega
  have := total n
  omega

/-- Input to the approximation argument. In indices 0,...,n-1 there are
two consecutive different outputs at indices in [n/5, 4n/5). -/
theorem interior_change (len : 32 ≤ n) :
    ∃ t, n ≤ 5*t ∧ 5*(t+1) < 4*n ∧ run Counter.one t 0 ≠ run Counter.one (t+1) 0 := by
  have old : 8 ≤ n/4 := by omega
  obtain ⟨u,lo,hi,h0⟩ := center_window false old
  obtain ⟨v,l,r,h1⟩ := center_window true old
  change u < 8*(n/4)/5 at hi
  change v < 16*(n/4)/5 at r
  apply Classical.byContradiction
  intro none
  have flat (t : Nat) (a : n/4 ≤ t) (b : 5*t < 4*n) :
      run Counter.one t 0 = run Counter.one (n/4) 0 := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases eq : n/4 = t+1
      · rw [eq]
      have same : run Counter.one t 0 = run Counter.one (t+1) 0 :=
        Classical.byContradiction fun ne => none ⟨t,by omega,b,ne⟩
      exact same.symm.trans (ih (by omega) (by omega))
  have eq := (flat u lo (by omega)).trans (flat v l (by omega)).symm
  rw [h0,h1] at eq
  contradiction

end Rule30.PrizePolynomial
