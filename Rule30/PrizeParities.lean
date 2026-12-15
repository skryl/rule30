import Rule30.PrizeTapSpacing
import Rule30.PrizeDiscrepancy

/-!
Exact joint laws for the OR corrections in the single-site orbit.

PrizeBias compares taps of one parity at the center. Here each tap
has its own earlier starting coordinate, with both parity classes
included in the same word. The starting coordinate can be anywhere
strictly before the tap on its parity class. Continuing the two paths
to an arbitrary shared endpoint, including the center, cancels their
common tail.

The sampling progression fixes the lower phases. At each new level,
the entire moving prefix below its tap has returned, while that tap
has flipped. The resulting triangular code gives exact uniformity
of the differences and a four-candidate bound on prediction of the
individual center corrections. The two actual center bits need not
be uniform in this argument.
-/

namespace Rule30.Prize.Parities
open Carrier Clock Counter Discrepancy

variable {k m s t r q u i j : Nat}

/-- The sample at moving coordinate r which lies on a rightward
path to center time 2t + (r mod 2), when r/2 ≤ t. -/
def source (r t : Nat) := read (r-r/2+t) r

/-- The parity of the OR gates along the path from r to q. Both
coordinates belong to the same parity class in the theorems below. -/
def segment (r q t : Nat) := path r (r-r/2+t) (q/2-r/2)

theorem transport (le : r ≤ q) (same : r%2 = q%2) (t : Nat) :
    segment r q t = (source r t ^^ source q t) := by
  have eq := Discrepancy.transport r (r-r/2+t) (q/2-r/2)
  rw [show r-r/2+t+(q/2-r/2) = q-q/2+t by omega,
    show r+2*(q/2-r/2) = q by omega] at eq
  rw [segment,source,source,eq]
  exact (show ∀ a b : Bool, b = (a ^^ (a ^^ b)) by decide) _ _

/-- Continuing both paths to the same endpoint does not change
their relative parity. The endpoint may vary with time. -/
theorem continue_to (le : r ≤ q) (more : q ≤ u)
    (same : r%2 = q%2) (same' : q%2 = u%2) (t : Nat) :
    (segment r u t ^^ segment q u t) = segment r q t := by
  rw [transport (Nat.le_trans le more) (same.trans same'), transport more same',
    transport le same]
  exact (show ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) by decide) _ _ _

theorem to_center (le : r ≤ q) (same : r%2 = q%2) (late : q/2 ≤ t) :
    (parity r (t-r/2) ^^ parity q (t-q/2)) = segment r q t := by
  have endAt := continue_to le (show q ≤ 2*t+q%2 by omega) same (by omega) t
  rw [segment, segment, show (2*t+q%2)/2=t by omega,
    show r-r/2+t = r+(t-r/2) by omega, show q-q/2+t=q+(t-q/2) by omega] at endAt
  exact endAt

private theorem old (before : r < tap i) (late : ready i ≤ t) :
    source r (t+2^i) = source r t := by
  rw [source,source,← Nat.add_assoc, read_eq,read_eq]
  exact ((clock i).prior.later (show ready i ≤ r-r/2+t by omega)) _ (by omega)

/-- The whole segment flips even when its starting coordinate is
not a tap. Every lower coordinate has already returned by this delay. -/
theorem segment_flip (before : r < tap i) (same : r%2 = tap i%2) (late : ready i ≤ t) :
    segment r (tap i) (t+2^i) = !segment r (tap i) t := by
  rw [transport (by omega) same,transport (by omega) same,old before late]
  unfold source
  rw [← Nat.add_assoc (tap i-tap i/2),Counter.flip i _ (by omega)]
  simp

/-- Exact joint uniformity in a single progression of sample times.
Each m-bit word occurs once, with no averaging over the starting phase. -/
def Uniform (k m s : Nat) (f : Nat → Nat → Bool) :=
  ∀ w : Nat → Bool, ∃ d < 2^m,
    (∀ i < m, f i (s+2^k*d) = w i) ∧
    ∀ e < 2^m, (∀ i < m, f i (s+2^k*e) = w i) → e = d

private theorem doubles {f : Nat → Bool}
    (anti : ∀ t ≥ s, f (t+2^i) = !f t) (lt : i < j) (late : s ≤ t) :
    f (t+2^j) = f t := by
  induction j generalizing t with
  | zero => omega
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_two,← Nat.add_assoc]
    by_cases base : i=j
    · subst j
      rw [anti _ (Nat.le_trans late (Nat.le_add_right ..)),anti _ late,Bool.not_not]
    rw [ih (by omega) (Nat.le_trans late (Nat.le_add_right ..)),ih (by omega) late]

/-- Each new bit distinguishes the two lifts of a shorter address.
The starting stride 2^k keeps the first k counter phases fixed. -/
theorem of_flips {f : Nat → Nat → Bool}
    (anti : ∀ i < m, ∀ t ≥ s, f i (t+2^(k+i)) = !f i t) :
    Uniform k m s f := by
  intro w
  induction m with
  | zero => exact ⟨0,by decide,fun _ h => by omega,fun e he _ => by simpa using he⟩
  | succ m ih =>
    obtain ⟨d,lo,hit,unique⟩ := ih (fun i hi => anti i (by omega))
    have lift (e : Nat) : s+2^k*(e+2^m) = s+2^k*e+2^(k+m) := by
      rw [Nat.mul_add,← Nat.add_assoc,Nat.pow_add]
    have keep (i : Nat) (hi : i < m) (e : Nat) :
        f i (s+2^k*(e+2^m)) = f i (s+2^k*e) := by
      rw [lift]
      exact doubles (anti i (by omega)) (by omega) (Nat.le_add_right ..)
    have flip (e : Nat) :
        f m (s+2^k*(e+2^m)) = !f m (s+2^k*e) := by
      rw [lift,anti m (by omega) _ (Nat.le_add_right ..)]
    let choice := if f m (s+2^k*d) = w m then d else d+2^m
    rw [Nat.pow_succ]
    refine ⟨choice,by unfold choice;split <;> omega,?_,?_⟩
    · intro i hi
      by_cases last : i=m
      · subst i
        unfold choice
        split
        · assumption
        · rename_i ne
          rw [flip,← Bool.eq_not_of_ne (Ne.symm ne)]
      unfold choice
      split
      · exact hit _ (by omega)
      · rw [keep _ (by omega),hit _ (by omega)]
    intro e bound test
    have last := test m (by omega)
    by_cases lower : e < 2^m
    · have eq := unique e lower (fun i hi => test i (by omega))
      rw [eq] at last
      rw [eq]
      exact (if_pos last).symm
    let r := e-2^m
    have back : r+2^m=e := by unfold r;omega
    have first : r=d := unique r (by omega) (by
      intro i hi
      rw [← keep i hi,back,test _ (by omega)])
    rw [← back,first,flip] at last
    have ne : f m (s+2^k*d) ≠ w m := by rw [← last];simp
    rw [← back,first]
    exact (if_neg ne).symm

/-- Every moved sample sees precisely the same future below tap k. -/
theorem fixed_history (late : ready k ≤ s) (d y : Nat) (a : Int) (lo : a < tap k) :
    ray one (s+2^k*d+y) a = ray one (s+y) a := by
  rw [show s+2^k*d+y = s+y+2^k*d by omega]
  exact (((clock k).prior.later (show ready k ≤ s+y by omega)).times d) _ (by omega)

private theorem available (late : start (k+m) ≤ s) (lt : i < m) (now : s ≤ t) :
    ready (k+i) ≤ t ∧ tap (k+i)/2 ≤ t := by
  have good := Nat.le_trans (ready_mono (show k+i ≤ k+m-1 by omega)) (Nat.le_trans late now)
  have longer := Nat.mul_le_mul_left (tap (k+i)-1) (Nat.two_pow_pos (k+i))
  unfold ready at good
  exact ⟨good,by omega⟩

/-- A lower history can be read for arbitrarily many future ticks. -/
def history (i t : Nat) (y : Nat) (a : Int) : Bool :=
  if a < tap i then ray one (t+y) a else false

/-- Even an arbitrary Boolean function of all lower-column futures
at each level can be XORed into the new sample without affecting
the joint law. The function has no access to the absolute start time. -/
theorem masked (late : start (k+m) ≤ s) (mask : Nat → (Nat → Int → Bool) → Bool) :
    Uniform k m s (fun i t => source (tap (k+i)) t ^^ mask i (history (k+i) t)) := by
  apply of_flips
  intro i hi u hu
  have r := (available late hi hu).1
  have eq : history (k+i) (u+2^(k+i)) = history (k+i) u := by
    funext y a
    unfold history
    split
    · rename_i lo
      simpa using fixed_history r 1 y a lo
    rfl
  rw [eq]
  unfold source
  rw [← Nat.add_assoc, Counter.flip _ _ (by omega)]
  simp

/-- Choose an arbitrary lower moving coordinate of the same parity
for each of m consecutive taps. There is no common parity assumption
across the choices. -/
structure Cuts (k m : Nat) (a : Nat → Nat) : Prop where
  below : ∀ i < m, a i < tap (k+i)
  same : ∀ i < m, a i%2 = tap (k+i)%2

variable {a : Nat → Nat}

private theorem relative {f : Nat → Nat → Bool}
    (cuts : Cuts k m a) (late : start (k+m) ≤ s)
    (eq : ∀ i < m, ∀ t ≥ s, f i t = segment (a i) (tap (k+i)) t) : Uniform k m s f := by
  apply of_flips
  intro i hi u hu
  have r := (available late hi hu).1
  rw [eq i hi _ (Nat.le_trans hu (Nat.le_add_right ..)),eq i hi _ hu,
    segment_flip (cuts.below i hi) (cuts.same i hi) r]

/-- Joint law of the OR parities in the selected segments. -/
theorem segments (cuts : Cuts k m a) (late : start (k+m) ≤ s) :
    Uniform k m s (fun i t => segment (a i) (tap (k+i)) t) :=
  relative cuts late (fun _ _ _ _ => rfl)

/-- For every level and every sample the endpoint can be chosen
separately. The observed quantities are differences of path parities
from the cut and its tap to that same moving endpoint. -/
theorem intermediate (cuts : Cuts k m a) (late : start (k+m) ≤ s)
    (endAt : Nat → Nat → Nat)
    (beyond : ∀ i < m, ∀ t ≥ s, tap (k+i) ≤ endAt i t)
    (same : ∀ i < m, ∀ t ≥ s, tap (k+i)%2 = endAt i t%2) :
    Uniform k m s (fun i t =>
      segment (a i) (endAt i t) t ^^ segment (tap (k+i)) (endAt i t) t) := by
  apply relative cuts late
  intro i hi u hu
  exact continue_to (Nat.le_of_lt (cuts.below i hi)) (beyond i hi u hu)
    (cuts.same i hi) (same i hi u hu) u

/-- The same exact law holds for the corrections to the actual
center. The endpoint tick for level i is 2t + (tap (k+i) mod 2). -/
theorem center_joint (cuts : Cuts k m a) (late : start (k+m) ≤ s) :
    Uniform k m s (fun i t =>
      parity (a i) (t-a i/2) ^^ parity (tap (k+i)) (t-tap (k+i)/2)) := by
  apply relative cuts late
  intro i hi u hu
  exact to_center (Nat.le_of_lt (cuts.below i hi)) (cuts.same i hi) (available late hi hu).2

/-- The actual endpoint sign factors into the tap sample and its
path correction. Both parity classes use the same half-time t. -/
theorem center_read (q : Nat) (late : q/2 ≤ t) :
    run one (2*t+q%2) 0 = (source q t ^^ parity q (t-q/2)) := by
  rw [← Discrepancy.center, show 2*t+q%2=q+2*(t-q/2) by omega,
    anchored,source,show q+(t-q/2)=q-q/2+t by omega]

/-- Allow a predictor at each level to see the entire future below
that tap. A specified error pattern on the individual center-path
corrections is possible at most four times in the progression. The
four candidate indices correspond to the two actual center bits. -/
theorem four_candidates (late : start (k+m) ≤ s)
    (predict : Nat → (Nat → Int → Bool) → Bool) (w : Nat → Bool) :
    ∃ a b c d : Nat, ∀ e < 2^m,
      (∀ i < m, let t := s+2^k*e
                (parity (tap (k+i)) (t-tap (k+i)/2) ^^ predict i (history (k+i) t)) = w i) →
      e=a ∨ e=b ∨ e=c ∨ e=d := by
  let matchAt := fun e => ∀ i < m, let t := s+2^k*e
    (parity (tap (k+i)) (t-tap (k+i)/2) ^^ predict i (history (k+i) t)) = w i
  let C := fun e b => run one (2*(s+2^k*e)+b) 0
  have candidate (x y : Bool) :
      ∃ d : Nat, ∀ e < 2^m, matchAt e → C e 0=x → C e 1=y → e=d := by
    obtain ⟨d,_,_,unique⟩ :=
      masked late predict (fun i => (if tap (k+i)%2=0 then x else y) ^^ w i)
    refine ⟨d,fun e bound ok even odd => unique e bound (fun i hi => ?_)⟩
    have hit := ok i hi
    have now := Nat.le_add_right s (2^k*e)
    have actual := center_read _ (available late hi now).2
    have selected : (if tap (k+i)%2=0 then x else y) = C e (tap (k+i)%2) := by
      split
      · rename_i he; rw [he,even]
      · rename_i ho; rw [show tap (k+i)%2=1 by omega,odd]
    rw [selected,show C e (tap (k+i)%2) = _ from actual, ← hit]
    exact (show ∀ a b c : Bool, (a ^^ b) = ((a ^^ c) ^^ (c ^^ b)) by decide) _ _ _
  obtain ⟨a,aa⟩ := candidate false false
  obtain ⟨b,bb⟩ := candidate false true
  obtain ⟨c,cc⟩ := candidate true false
  obtain ⟨d,dd⟩ := candidate true true
  refine ⟨a,b,c,d,fun e he hit => ?_⟩
  cases even : C e 0 <;> cases odd : C e 1
  · exact Or.inl (aa _ he hit even odd)
  · exact Or.inr (Or.inl (bb _ he hit even odd))
  · exact Or.inr (Or.inr (Or.inl (cc _ he hit even odd)))
  · exact Or.inr (Or.inr (Or.inr (dd _ he hit even odd)))

/-- Start immediately beyond the preceding tap, advancing one more
cell when necessary to match the destination parity. -/
def interior : Nat → Nat
  | 0 => 1
  | i+1 => tap i+1+((tap i+1+tap (i+1))%2)

private theorem inside (i : Nat) : interior i < tap i ∧ interior i%2 = tap i%2 := by
  cases i with
  | zero => rw [interior,first_taps.1];decide
  | succ i =>
    have gap := TapWindows.spacing (clock i) (clock (i+1))
      (Counter.increasing (Nat.lt_succ_self _))
    rw [interior]
    omega

/-- The entire coordinate interval of one segment lies strictly
before the interval of any later segment. -/
theorem disjoint (lt : i < j) : tap i < interior j := by
  cases j with
  | zero => omega
  | succ j =>
    have le : tap i ≤ tap j := by
      rcases Nat.eq_or_lt_of_le (show i ≤ j by omega) with rfl|small
      · exact Nat.le_refl _
      exact Nat.le_of_lt (Counter.increasing small)
    rw [interior]
    omega

/-- From the third tap onward, each selected parity involves
at least ten consecutive OR gates. -/
theorem width (lo : 2 ≤ i) : 10 ≤ tap i/2-interior i/2 := by
  cases i with
  | zero => omega
  | succ i =>
    have even : 2 ∣ 2^i := by
      cases i with
      | zero => omega
      | succ j => rw [Nat.pow_succ];exact Nat.dvd_mul_left _ _
    have gap := TapSpacing.spacing_even (clock i) (clock (i+1))
      (Counter.increasing (Nat.lt_succ_self _)) even
    have same := (inside (i+1)).2
    rw [interior] at *
    omega

theorem interiors (k m : Nat) : Cuts k m (fun i => interior (k+i)) :=
  ⟨fun _ _ => (inside _).1,fun _ _ => (inside _).2⟩

/-- The disjoint segments exhibit every m-bit word exactly once
in each late window of 2^m consecutive half-times. -/
theorem disjoint_uniform (late : start m ≤ s) :
    Uniform 0 m s (fun i t => segment (interior i) (tap i) t) := by
  simpa using segments (interiors 0 m) (by simpa using late : start (0+m) ≤ s)

end Rule30.Prize.Parities
