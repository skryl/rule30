import Rule30.Crossing.Phases

/-!
A growing delimiter and repeated moving reads on a single autonomous
Rule 30 orbit. At each clock interval a copy of the two-bit reader
runs left on previously consumed tape until the first nonstandard
instruction. This is an unbounded physical scan. The launch schedule
and detection of the broken six-cell word are external.
-/
namespace Rule30.PhaseReader
open MovingCounter

/-- The separation between the initial data bit and the rightmost changed
site when the moving frame is inspected at the n-th clock interval. -/
def length (n : Nat) := (-site n).toNat

/-- Number of complete unchanged instructions before the delimiter. -/
def count (n : Nat) := (length n - 1) / 6

/-- Index, in increasing spatial order, within the first altered word. -/
def digit (n : Nat) := 6*(count n+1) - length n

theorem first_site : site 0 = -4 := by decide +kernel

theorem length_bounds (n : Nat) : n+4 ≤ length n ∧ length n ≤ 12*2^n := by
  have upper := (site_bounds n).1
  have lower (k : Nat) : site k ≤ -4-↑k := by
    induction k with
    | zero => rw [first_site]; omega
    | succ k ih => have := leftward k; omega
  have := lower n
  unfold length
  omega

theorem increasing_length (n : Nat) : length n < length (n+1) := by
  have := leftward n
  have := (site_bounds n).2
  unfold length
  omega

theorem length_site (n : Nat) : (length n:Int) = -site n :=
  Int.toNat_of_nonneg (by have := (site_bounds n).2; omega)

theorem digit_lt (n : Nat) : digit n < 6 := by
  have := (length_bounds n).1
  unfold digit count
  omega

theorem delimiter (n : Nat) :
    site n + 6*↑(count n) = -6 + (digit n:Int) := by
  have := (length_bounds n).1
  have := length_site n
  unfold digit count
  omega

theorem decode_length (n : Nat) : length n = 6*(count n+1) - digit n := by
  have := delimiter n
  have := length_site n
  omega

theorem arbitrarily_long (m : Nat) : m ≤ count (6*m) := by
  have := (length_bounds (6*m)).1
  unfold count
  omega

/-- The full scan, including the detection tick, fits strictly between
one launch and the next. -/
theorem disjoint (n : Nat) : span n + 4*count n < span (n+1) := by
  have := (length_bounds n).2
  have := Nat.two_pow_pos n
  unfold count span
  rw [Nat.pow_succ]
  omega

/-- At the n-th launch, the reader starts at physical site span n.
Its k-th checkpoint is two sites farther left for each four ticks. -/
def scanRow (b : Bool) (n k : Nat) : Row :=
  fun i => run (seed b) (span n+4*k) (↑(span n)-2*↑k+i)

private theorem pivot (n k : Nat) :
    Rightmost (scanRow true n k) (frame (seed true) k) (site n+6*k) := by
  have h := single n (4*k)
  rw [Nat.add_comm] at h
  have e (i : Int) : scanRow true n k i =
      front (seed true) (span n + 4*k) (i-6*k) := by
    unfold scanRow front
    congr 1
    omega
  have f (i : Int) : frame (seed true) k i =
      front (seed true) (4*k) (i-6*k) := by
    unfold frame front
    congr 1
    omega
  constructor
  · rw [e,f,Int.add_sub_cancel]
    exact h.1
  · intro i hi
    rw [e,f]
    exact h.2 _ (by omega)

private theorem earlier_site {n k : Nat} (hk : k ≤ count n) :
    site n+6*(k:Int) < 0 := by
  have e := delimiter n
  have := digit_lt n
  omega

private theorem initial_reader (k : Nat) :
    Prefix (frame (seed true) k) true ∧
      Register (frame (seed true) k) false (iterate true (false,true) k).2 := by
  have e := orbit outline init k
  have low (t : Nat) : (iterate true (false,true) t).1 = false := by
    induction t with
    | zero => rfl
    | succ t ih => simp [iterate,act,ih]
  rwa [low] at e

/-- The moving secondary copy remains a valid register through the
delimiter, including both data cells and all separators. -/
theorem reader (n k : Nat) (hk : k ≤ count n) :
    Register (scanRow true n k) false (iterate true (false,true) k).2 := by
  have p := (initial_reader k).2
  have h := earlier_site hk
  constructor <;> rw [(pivot n k).2 _ (by omega)]
  · exact p.low
  · exact p.at1
  · exact p.at2
  · exact p.at3
  · exact p.high

theorem intact (n k : Nat) (hk : k < count n) : Command (scanRow true n k) true := by
  have p := (initial_reader k).1.command
  have h := earlier_site (show k+1 ≤ count n by omega)
  constructor <;> rw [(pivot n k).2 _ (by omega)]
  · exact p.mode
  · exact p.at5
  · exact p.at4
  · exact p.at3
  · exact p.at2
  · exact p.at1

/-- A six-site detector reporting the rightmost nonstandard bit. -/
def Hit (x : Row) (d : Nat) :=
  d < 6 ∧ x (-6+d) ≠ bg (-6+d) ∧
    ∀ i : Nat, d < i → i < 6 → x (-6+i) = bg (-6+i)

theorem normal {x : Row} (h : Prefix x true) (i : Int) (hi : i < 0) :
    x i = bg i := by
  rw [h _ hi,marker]
  split
  · rcases show i = -4 ∨ i = -3 ∨ i = -2 ∨ i = -1 by omega with h|h|h|h <;> rw [h] <;> rfl
  · rfl

theorem hit (n : Nat) : Hit (scanRow true n (count n)) (digit n) := by
  have p := (initial_reader (count n)).1
  have h := pivot n (count n)
  rw [delimiter] at h
  have small := digit_lt n
  refine ⟨small,?_,?_⟩
  · rw [← normal p _ (by omega)]
    exact h.1
  · intro i greater lt
    rw [h.2 _ (by omega),normal p _ (by omega)]

theorem hit_unique {x : Row} {d e : Nat} (h : Hit x d) (g : Hit x e) : d = e := by
  by_cases lt : d < e
  · exact False.elim (g.2.1 (h.2.2 e lt g.1))
  by_cases gt : e < d
  · exact False.elim (h.2.1 (g.2.2 d gt h.1))
  omega

theorem miss {x : Row} (h : Command x true) (d : Nat) : ¬Hit x d := by
  rintro ⟨hd,ne,_⟩
  apply ne
  rcases show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 by omega with h'|h'|h'|h'|h'|h'
  · subst d; exact h.mode
  · subst d; exact h.at5
  · subst d; exact h.at4
  · subst d; exact h.at3
  · subst d; exact h.at2
  · subst d; exact h.at1

/-- Changing only the activation bit at tick zero removes every delimiter. -/
theorem no_activation (n k : Nat) : Command (scanRow false n k) true := by
  have e : scanRow false n k = frame bg k := by
    funext i
    have p := congrFun (show front bg (span n + 4*k) = front bg (4*k) by
      rw [combine,span,cycles]) (i-6*k)
    unfold front at p
    unfold scanRow frame
    rw [inactive,show ↑(span n)-2*(k:Int)+i=i-6*k+↑(span n+4*k) by omega,
      p, show i-6*k+↑(4*k)=i-2*k by omega]
  rw [e]
  have pre : Prefix bg true := by
    intro i hi
    rw [← normal outline i hi, outline _ hi]
  have reg : Register bg true true := by constructor <;> rfl
  exact (orbit pre reg k).1.command


theorem step_scan (b : Bool) (n k : Nat) :
    scanRow b n (k+1) = turn (scanRow b n k) := by
  funext i
  have e := shift (run (seed b) (span n + 4*k)) (↑(span n) - 2*↑k) 4 (i-2)
  unfold atSite at e
  unfold scanRow turn
  rw [Nat.mul_succ,← Nat.add_assoc,run_add,e]
  congr 1
  omega

theorem mode_hit {x : Row} (h : Hit x 0) : Command x false := by
  constructor
  · have ne : x (-6) ≠ true := h.2.1
    exact Bool.eq_false_iff.mpr ne
  · exact h.2.2 1 (by decide) (by decide)
  · exact h.2.2 2 (by decide) (by decide)
  · exact h.2.2 3 (by decide) (by decide)
  · exact h.2.2 4 (by decide) (by decide)
  · exact h.2.2 5 (by decide) (by decide)

/-- If the first changed bit is the mode, the receiver flips its low bit.
The next five cells remain a valid encoding. -/
theorem changed (n : Nat) (d : digit n = 0) :
    Register (scanRow true n (count n+1)) true
      (!(iterate true (false,true) (count n)).2) := by
  have h := hit n
  rw [d] at h
  rw [step_scan]
  simpa using (reader n (count n) (Nat.le_refl _)).act (mode_hit h)

def early (n : Nat) := span n + phase (site n) + 4
def finish (n : Nat) := span n + 4*count n

/-- On a long enough scan an earlier instruction on the delimiter's
right-moving ray produces zero before the receiver arrives. -/
theorem early_read (n : Nat) (h : 23 ≤ length n) :
    early n < finish n ∧ front (seed true) (early n) (site n) = false := by
  have e := length_site n
  have pulse := aligned true true n 0 0 (by simp) (by omega)
  have low := pulse.execute.low
  rw [← combine] at low
  constructor
  · unfold finish early count
    have := phase_le (site n)
    omega
  · simpa [atSite,waitBit,early] using low

/-- A counterfactual diagnostic. Flip only the earlier computed data bit,
then let Rule 30 continue unchanged up to the arrival of the reader. -/
def revised (n : Nat) : Row :=
  let out := front (seed true) (early n)
  fun i => front (edit out (site n) true) (finish n - early n) (i - 6*count n)

theorem edit_difference (n : Nat) (h : 23 ≤ length n) :
    Rightmost (revised n) (scanRow true n (count n)) (-6+digit n) := by
  obtain ⟨le,low⟩ := early_read n h
  have ne : Rightmost (edit (front (seed true) (early n)) (site n) true)
      (front (seed true) (early n)) (site n) := by
    constructor
    · simp [edit,low]
    · intro i gt
      simp [edit, Int.ne_of_gt gt]
  have same (i : Int) : scanRow true n (count n) i =
      front (front (seed true) (early n)) (finish n - early n) (i - 6*count n) := by
    rw [← combine,Nat.add_sub_of_le (Nat.le_of_lt le)]
    unfold scanRow front finish
    congr 1
    omega
  have change := persistent ne (finish n - early n)
  have e := delimiter n
  constructor
  · unfold revised
    rw [same,show (-6:Int)+digit n-6*count n=site n by omega]
    exact change.1
  · intro i gt
    rw [same]
    exact change.2 _ (by omega)

theorem corrected (n : Nat) (h : 23 ≤ length n) :
    revised n (-6+digit n) = bg (-6+digit n) ∧ ¬Hit (revised n) (digit n) := by
  have eq := (show ∀ a b c : Bool, a ≠ b → b ≠ c → a = c by decide) _ _ _
    (edit_difference n h).1 (hit n).2.1
  exact ⟨eq,fun wrong => wrong.2.1 eq⟩

/-- In the mode case, changing only the earlier output restores the
full original command. The receiver now keeps zero instead of writing one. -/
theorem reprogram (n : Nat) (h : 23 ≤ length n) (d : digit n = 0) :
    Command (revised n) true ∧ Register (turn (revised n)) false
      (!(iterate true (false,true) (count n)).2) := by
  have eq := (edit_difference n h).2
  have low := (corrected n h).1
  have h₀ := hit n
  rw [d] at eq low h₀
  have normal := mode_hit h₀
  have mode : Command (revised n) true := by
    constructor
    · exact low
    all_goals rw [eq _ (by omega)]
    · exact normal.at5
    · exact normal.at4
    · exact normal.at3
    · exact normal.at2
    · exact normal.at1
  have r := reader n (count n) (Nat.le_refl _)
  have reg : Register (revised n) false (iterate true (false,true) (count n)).2 := by
    constructor <;> rw [eq _ (by omega)]
    · exact r.low
    · exact r.at1
    · exact r.at2
    · exact r.at3
    · exact r.high
  exact ⟨mode, by simpa using reg.act mode⟩

end Rule30.PhaseReader
