import Rule30.PrizeDiscrepancy

/-!
Sample the center on ticks of one parity. Corrections from taps
ending on this same class share the center factor. Their signs,
together with the center sign, are mutually orthogonal on every
common late clock cycle. All statements are finite identities.
-/
namespace Rule30.PrizeBias
open Counter Prize.Discrepancy

variable {n m k i j s b : Nat} {f g h : Nat → Int}

private theorem total_congr {v : Nat → Int} (eq : ∀ i < n, f i = v i) :
    total f n = total v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi => eq i (by omega)), eq n (by omega)]

private theorem total_const (a : Int) (n : Nat) :
    total (fun _ => a) n = (n : Int) * a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Int.add_mul]

private theorem total_sub (f g : Nat → Int) (a : Int) (n : Nat) :
    total (fun t => f t - a*g t) n = total f n - a*total g n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, total, total, ih, Int.mul_add]
    omega

private theorem total_scale (f : Nat → Int) (a : Int) (n : Nat) :
    total (fun t => a*f t) n = a*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, total, ih, Int.mul_add]

private theorem total_split (f : Nat → Int) (n m : Nat) :
    total f (n+m) = total f n + total (fun t => f (n+t)) m := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [← Nat.add_assoc,total,ih,total,Int.add_assoc]

private theorem cancel (lt : i < k) (opposite : ∀ u, f (u+2^i) = -f u) :
    total f (2^k) = 0 := by
  induction k generalizing f with
  | zero => omega
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two, total_split]
    by_cases same : i = k
    · subst k
      have eq : (fun t => f (2^i+t)) = (fun t => -1 * f t) := by
        funext t
        rw [Nat.add_comm,opposite,Int.neg_one_mul]
      rw [eq,total_scale]
      omega
    · have smaller : i < k := by omega
      rw [ih smaller opposite, ih smaller (f:=fun t => f (2^k+t)) (by
        intro u
        dsimp only
        rw [← Nat.add_assoc,opposite])]
      rfl

def inner (n : Nat) (f g : Nat → Int) := total (fun t => f t * g t) n

private theorem symm (n : Nat) (f g : Nat → Int) : inner n f g = inner n g f := by
  unfold inner
  exact total_congr fun _ _ => Int.mul_comm ..

private theorem linear (n : Nat) (f g h : Nat → Int) (a : Int) :
    inner n (fun t => f t - a*g t) h = inner n f h - a * inner n g h := by
  unfold inner
  simp only [Int.sub_mul,Int.mul_assoc]
  exact total_sub _ _ _ _

private theorem positive (n : Nat) (f : Nat → Int) : 0 ≤ inner n f f := by
  unfold inner
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [total, ← Int.natAbs_mul_self]
    omega

private theorem energy (v : Nat → Nat → Int) (a : Nat → Int) (y : Nat → Int)
    (diag : ∀ i < m, inner n (v i) (v i) = n)
    (off : ∀ i j, i < j → j < m → inner n (v i) (v j) = 0)
    (aligned : ∀ i < m, inner n y (v i) = (n : Int) * a i) :
    (n : Int) * total (fun i => a i * a i) m ≤ inner n y y := by
  induction m generalizing y with
  | zero => simpa [total] using positive n y
  | succ m ih =>
    let z := fun t => y t - a m * v m t
    have now := aligned m (by omega)
    have perpendicular : inner n z (v m) = 0 := by
      unfold z
      rw [linear,now,diag m (by omega),Int.mul_comm]
      omega
    have identity : inner n z z = inner n y y - n*(a m*a m) := by
      calc inner n z z
        _ = inner n y z := by rw [show inner n z z = inner n y z -
          a m * inner n (v m) z from linear .., symm n (v m) z, perpendicular]; simp
        _ = _ := by
          rw [symm n y z,show inner n z y = inner n y y -
            a m * inner n (v m) y from linear .., symm n (v m) y,now,Int.mul_left_comm (a m)]
    have tail := ih z (fun i hi => diag i (by omega))
      (fun i j lt hj => off i j lt (by omega)) (by
        intro i hi
        unfold z
        rw [linear, aligned i (by omega), symm n (v m) (v i), off i m hi (by omega)]
        simp)
    rw [total, Int.mul_add]
    rw [identity] at tail
    omega

/-- Integral Bessel inequality for orthogonal sign vectors. -/
theorem bessel (v : Nat → Nat → Int) (pos : 0 < n)
    (diag : ∀ i < m, inner n (v i) (v i) = n)
    (off : ∀ i j, i < j → j < m → inner n (v i) (v j) = 0) :
    total (fun i => total (v i) n * total (v i) n) m ≤ (n : Int) * n := by
  have h := energy v (fun i => total (v i) n) (fun _ => (n : Int)) diag off (by
    intro i _
    exact total_scale _ _ _)
  rw [inner,total_const] at h
  exact Int.le_of_mul_le_mul_left h (Int.ofNat_pos.mpr pos)

/-- Threshold for using any of the first k taps at half-time s.
The common endpoint is the physical tick 2*s+b. -/
def threshold (k : Nat) := max (ready (k-1)) (tap (k-1)/2)

/-- The first m entries of v are strictly increasing tap numbers below
k, with all physical tap positions of parity b. -/
structure Family (b k m : Nat) (v : Nat → Nat) : Prop where
  bound : ∀ j < m, v j < k
  same : ∀ j < m, tap (v j) % 2 = b
  increasing : ∀ i j, i < j → j < m → v i < v j

variable {v : Nat → Nat} {r : Nat}

private theorem Family.rank (family : Family b k m v) (j : Nat) (lt : j < m) : j ≤ v j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := family.increasing j (j+1) (by omega) lt
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (by omega)) this)

theorem Family.length (family : Family b k m v) : m ≤ k := by
  apply Classical.byContradiction
  intro bad
  have hi := family.bound k (by omega)
  have lo := family.rank k (by omega)
  omega

private theorem available (late : threshold k ≤ s) (lt : i < k) :
    ready i ≤ s ∧ tap i/2 ≤ s := by
  have hi : i ≤ k-1 := by omega
  have low := ready_mono hi
  have high : tap i ≤ tap (k-1) := by
    rcases Nat.eq_or_lt_of_le hi with eq|lt
    · rw [eq]
      exact Nat.le_refl _
    · exact Nat.le_of_lt (Counter.increasing lt)
  unfold threshold at late
  omega

/-- At half-time u, use the path ending at 2u + (tap i mod 2). -/
def correction (i u : Nat) := parity (tap i) (u-tap i/2)

def central (b u : Nat) := run one (2*u+b) 0

private def phase (i u : Nat) := read (tap i-tap i/2+u) (tap i)

/-- Coordinate zero is the center. The others are path corrections. -/
def observed (b s : Nat) (v : Nat → Nat) : Nat → Nat → Bool
  | 0, x => central b (s+x)
  | j+1, x => correction (v j) (s+x)

private def anchor (s : Nat) (v : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => false
  | j+1, x => phase (v j) (s+x)

private theorem connected (family : Family b k m v) (late : threshold k ≤ s)
    (hi : i ≤ m) (x : Nat) :
    observed b s v i x = (central b (s+x) ^^ anchor s v i x) := by
  cases i with
  | zero => simp [observed,anchor]
  | succ i =>
    have lt : i < m := hi
    have small := (available late (family.bound i lt)).2
    have pos := family.same i lt
    let j := s+x-tap (v i)/2
    have time : 2*(s+x)+b = tap (v i)+2*j := by unfold j; omega
    have start : tap (v i)-tap (v i)/2+(s+x) = tap (v i)+j := by unfold j; omega
    rw [observed, anchor, central, time, ← center, anchored, phase, start]
    unfold correction j
    exact (show ∀ a b : Bool, b = ((a ^^ b) ^^ a) by decide) _ _

private theorem contrast (family : Family b k m v) (late : threshold k ≤ s)
    (hi : i ≤ m) (hj : j ≤ m) (x : Nat) :
    (observed b s v i x ^^ observed b s v j x) = (anchor s v i x ^^ anchor s v j x) := by
  rw [connected family late hi,connected family late hj]
  exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (a ^^ c)) = (b ^^ c) by decide) _ _ _

private theorem preserved (family : Family b k m v) (late : threshold k ≤ s)
    (le : i ≤ j) (lt : j < m) (x : Nat) :
    anchor s v i (x+2^(v j)) = anchor s v i x := by
  cases i with
  | zero => rfl
  | succ i =>
    have h := family.increasing i j le lt
    have r := (available late (family.bound j lt)).1
    rw [anchor,anchor,phase,phase,← Nat.add_assoc,← Nat.add_assoc,preserve h (by omega), Nat.add_assoc]

private theorem complemented (family : Family b k m v) (late : threshold k ≤ s)
    (lt : j < m) (x : Nat) :
    anchor s v (j+1) (x+2^(v j)) = !anchor s v (j+1) x := by
  have r := (available late (family.bound j lt)).1
  rw [anchor,anchor,phase,phase,← Nat.add_assoc,← Nat.add_assoc,flip (v j) _ (by omega), Nat.add_assoc]

private theorem cross_flip (family : Family b k m v) (late : threshold k ≤ s)
    (le : i ≤ j) (lt : j < m) (x : Nat) :
    (observed b s v i (x+2^(v j)) ^^ observed b s v (j+1) (x+2^(v j))) =
    !(observed b s v i x ^^ observed b s v (j+1) x) := by
  rw [contrast family late (by omega : i ≤ m) (by omega : j+1 ≤ m),
      contrast family late (by omega : i ≤ m) (by omega : j+1 ≤ m),
      preserved family late le lt, complemented family late lt]
  simp

/-- Convert the observation to a sign, with zero positive. -/
def wave (b s : Nat) (v : Nat → Nat) (i x : Nat) := sign (observed b s v i x)

private theorem norm (b s : Nat) (v : Nat → Nat) (i n : Nat) :
    inner n (wave b s v i) (wave b s v i) = n := by
  have point (x : Nat) : wave b s v i x * wave b s v i x = 1 := by
    unfold wave
    cases observed b s v i x <;> decide
  rw [inner, total_congr (v:=fun _ => 1) (fun i _ => point i),total_const, Int.mul_one]

/-- Center and correction signs have pairwise zero correlations over
the same complete clock cycle, for every sufficiently late start. -/
theorem orthogonal (family : Family b k m v) (late : threshold k ≤ s)
    (lt : i < j) (hi : j ≤ m) :
    inner (2^k) (wave b s v i) (wave b s v j) = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    unfold inner
    apply cancel (family.bound j hi)
    intro x
    exact (show ∀ a b c d : Bool, (a ^^ b) = !(c ^^ d) →
      sign a * sign b = -(sign c * sign d) by decide) _ _ _ _
      (cross_flip family late (by omega : i ≤ j) hi x)

/-- The signed center sum at i=0 or the signed sum of correction i-1. -/
def bias (b s k : Nat) (v : Nat → Nat) (i : Nat) := total (wave b s v i) (2^k)

/-- After dividing by the squared sample size, the sum of squared
mean signs, including that of the center, is at most one. -/
theorem bias_bound (family : Family b k m v) (late : threshold k ≤ s) :
    total (fun i => bias b s k v i * bias b s k v i) (m+1) ≤
      ((2^k : Nat) : Int) * (2^k : Nat) := by
  exact bessel (wave b s v) (Nat.pow_pos (by decide)) (fun i _ => norm ..)
    (fun _ _ lt hj => orthogonal family late lt (by omega))

/-- Compare the n observations after coordinate r with coordinate r.
For r=0 the reference is the center. For r=1 the reference is the
first correction. The prescribed difference word is w(0),...,w(n-1). -/
def pattern (b s : Nat) (v : Nat → Nat) (r : Nat) (w : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, x => pattern b s v r w n x &&
      ((observed b s v r x ^^ observed b s v (r+n+1) x) == w n)

private theorem earlier (family : Family b k m v) (late : threshold k ≤ s)
    (lt : j < m) (le : r+n ≤ j) (w : Nat → Bool) (x : Nat) :
    pattern b s v r w n (x+2^(v j)) = pattern b s v r w n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pattern,pattern,ih (by omega),
      contrast family late (by omega : r ≤ m) (by omega : r+n+1 ≤ m),
      contrast family late (by omega : r ≤ m) (by omega : r+n+1 ≤ m),
      preserved family late (by omega : r ≤ j) lt,
      preserved family late (by omega : r+n+1 ≤ j) lt]

private def indicator (x : Bool) : Int := x.toNat

/-- Count matching half-times in the window of length 2^k starting at s. -/
def countPatterns (b s k : Nat) (v : Nat → Nat) (r : Nat) (w : Nat → Bool) (n : Nat) :=
  total (fun x => indicator (pattern b s v r w n x)) (2^k)

private theorem halved (family : Family b k m v) (late : threshold k ≤ s)
    (lt : r+n < m) (w : Nat → Bool) :
    countPatterns b s k v r w n = 2 * countPatterns b s k v r w (n+1) := by
  let test := fun n x => indicator (pattern b s v r w n x)
  have split : total (fun x => test n x - 2 * test (n+1) x) (2^k) = 0 := by
    apply cancel (family.bound (r+n) lt)
    intro x
    unfold test
    simp only [pattern, earlier family late lt (Nat.le_refl (r+n)) w x,
      cross_flip family late (show r ≤ r+n by omega) lt x]
    exact (show ∀ a b c : Bool, indicator a - 2 * indicator (a && ((!b) == c)) =
      -(indicator a - 2 * indicator (a && (b == c))) by decide) _ _ _
  rw [total_sub] at split
  exact Int.sub_eq_zero.mp split

/-- Every relative bit pattern occurs equally often, even though the
center and the individual corrections need not be balanced. -/
theorem uniform (family : Family b k m v) (late : threshold k ≤ s)
    (fits : r+n ≤ m) (w : Nat → Bool) :
    countPatterns b s k v r w n = ((2^(k-n) : Nat) : Int) := by
  induction n with
  | zero => simp [countPatterns, pattern, indicator, total_const]
  | succ n ih =>
    have size := family.length
    have h := halved family late (by omega : r+n < m) w
    rw [ih (by omega), show k-n = k-(n+1)+1 by omega, Nat.pow_succ, Int.ofNat_mul] at h
    omega

private theorem widen (family : Family b k m v) : Family b (k+1) m v :=
  ⟨fun i hi => Nat.lt_succ_of_lt (family.bound i hi), family.same, family.increasing⟩

private def Beyond (a n : Nat) (v : Nat → Nat) := ∀ j < n, a ≤ v j

private theorem enlarge {a : Nat} (family : Family b k m v) (after : Beyond a m v)
    (le : a ≤ k) (p : tap k % 2 = b) :
    ∃ w, Family b (k+1) (m+1) w ∧ Beyond a (m+1) w := by
  refine ⟨fun i => if i < m then v i else k, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i _
    split
    · exact Nat.lt_succ_of_lt (family.bound i (by omega))
    · omega
  · intro i _
    split
    · exact family.same i (by omega)
    · exact p
  · intro i j lt hj
    rw [if_pos (by omega : i < m)]
    split
    · exact family.increasing i j lt (by omega)
    · exact family.bound i (by omega)
  · intro i _
    dsimp only
    split
    · exact after i (by omega)
    · exact le

private theorem partition (a k : Nat) :
    ∃ l r : Nat, ∃ v w, l+r = k ∧ Family 0 (a+k) l v ∧ Beyond a l v ∧
      Family 1 (a+k) r w ∧ Beyond a r w := by
  induction k with
  | zero =>
    exact ⟨0,0,fun _ => 0,fun _ => 0,rfl,
      ⟨by intros; omega,by intros; omega,by intros; omega⟩,fun i hi => by omega,
      ⟨by intros; omega,by intros; omega,by intros; omega⟩,fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨l,r,v,w,eq,left,vl,right,wr⟩ := ih
    by_cases h : tap (a+k) % 2 = 0
    · obtain ⟨u,more,low⟩ := enlarge left vl (by omega) h
      exact ⟨l+1,r,u,w,by omega,more,low,widen right,wr⟩
    · obtain ⟨u,more,low⟩ := enlarge right wr (by omega) (by omega)
      exact ⟨l,r+1,v,u,by omega,widen left,vl,more,low⟩

private theorem shorten (family : Family b k m v) (le : n ≤ m) : Family b k n v :=
  ⟨fun i hi => family.bound i (by omega), fun i hi => family.same i (by omega),
    fun i j lt hj => family.increasing i j lt (by omega)⟩

/-- Among any 2m consecutive clocks we can use m of the same parity. -/
theorem family_exists (a m : Nat) : ∃ b v, Family b (a+2*m) m v ∧ ∀ j < m, a ≤ v j := by
  obtain ⟨l,r,v,w,eq,left,vl,right,wr⟩ := partition a (2*m)
  by_cases le : m ≤ l
  · exact ⟨0,v,shorten left le,fun j hj => vl j (by omega)⟩
  · exact ⟨1,w,shorten right (by omega),fun j hj => wr j (by omega)⟩

private theorem above (f : Nat → Int) (a : Int) (pos : 0 < m)
    (all : ∀ i < m, a < f i) : (m : Int) * a < total f m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [total, Int.natCast_succ, Int.add_mul, Int.one_mul]
    have more := all m (by omega)
    cases m with
    | zero => simpa [total] using more
    | succ m =>
      have := ih (by omega) (fun i hi => all _ (by omega))
      omega

private theorem below_average (g : Nat → Int) (pos : 0 < m) :
    ∃ j < m, (m : Int)*g j ≤ total g m := by
  apply Classical.byContradiction
  intro none
  have high := above (fun j => (m : Int)*g j) (total g m) pos (fun j hj =>
    Int.lt_of_not_ge fun le => none ⟨j,hj,le⟩)
  rw [total_scale] at high
  omega

/-- At least one correction has squared bias at most the unused
portion of the center budget divided by the number of corrections. -/
theorem small_bias (family : Family b k m v) (late : threshold k ≤ s) (pos : 0 < m) :
    ∃ i < m, bias b s k v 0 * bias b s k v 0 +
      m*(bias b s k v (i+1) * bias b s k v (i+1)) ≤ ((2^k : Nat) : Int) * (2^k : Nat) := by
  let sq := fun i => bias b s k v i * bias b s k v i
  have upper : total sq (m+1) ≤ ((2^k : Nat) : Int) * (2^k : Nat) := bias_bound family late
  rw [Nat.add_comm m 1, total_split, show total sq 1 = sq 0 by simp [total]] at upper
  obtain ⟨i,lt,h⟩ := below_average (fun j => sq (1+j)) pos
  rw [Nat.add_comm 1 i] at h
  exact ⟨i,lt,Int.le_trans (Int.add_le_add_left h (sq 0)) upper⟩

/-- For every sufficiently late window of length 2^(a+2m), some
tap among the 2m starting at a has absolute mean correction sign
at most 1/sqrt(m). Its choice can depend on the window. -/
theorem high_tap (a : Nat) (pos : 0 < m) (late : threshold (a+2*m) ≤ s) :
    ∃ i, a ≤ i ∧ i < a+2*m ∧
      let n := 2^(a+2*m)
      let u := total (fun x => sign (correction i (s+x))) n
      (m : Int) * (u*u) ≤ (n : Int) * n := by
  obtain ⟨b,v,family,low⟩ := family_exists a m
  obtain ⟨i,hi,h⟩ := small_bias family late pos
  refine ⟨v i, low i hi, family.bound i hi, ?_⟩
  have nonneg : 0 ≤ bias b s (a+2*m) v 0 * bias b s (a+2*m) v 0 := by
    rw [← Int.natAbs_mul_self]
    omega
  exact Int.le_trans (Int.le_add_of_nonneg_left nonneg) h

end Rule30.PrizeBias
