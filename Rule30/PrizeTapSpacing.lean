import Rule30.PrizeTapWindows
import Rule30.CenterMasks

/-!
A sharp separation theorem for moving taps. The echo after the first
tap has a complementary phase at delay p. A second tap at distance d
forces an equal pair immediately before its guard, and the three sites
ending at the first member of the pair obey an AND constraint.

For d ≥ 7 the m = d−4 sites from the echo through that first member
therefore evolve in a finite graph. The left exterior is permanently
high. We allow the echo bit at the next tick to be chosen freely.
Two copies, p ticks apart, would admit complementary echo sequences.
For 3 ≤ m ≤ 16 the kernel checks this impossible even when only 11
opposite bits and 20 more unrestricted steps are required. Widths 1
and 2 are handled separately by the local rule.
-/

namespace Rule30.Prize.TapSpacing
open Carrier Clock Center Center.Masks Center.Reverse TapWindows

/-- Bit u indicates whether word u has its third-last bit equal to
the AND of its two final bits. -/
private def valid (m : Nat) :=
  let z := zeroes m (m-2) ||| zeroes m (m-1)
  full m ^^^ (z ^^^ zeroes m (m-3))

/-- Take predecessors, allowing both choices of the next echo.
The two uses of compact eliminate the fresh echo and fix the high input. -/
private def before (m S : Nat) :=
  let p := compact (m-1) (S ||| (S >>> 1)) (m-1)
  compact m ((image (m-1) p) >>> 1) m &&& valid m

private def future (m : Nat) : Nat → Nat
  | 0 => valid m
  | k+1 => before m (future m k)

/-- Search for paired predecessors with opposite low bits at every step.
A true result certifies that both paths cannot exist together. -/
private def separate (m : Nat) : Nat → Nat → Nat → Bool
  | a,b,0 => a==0 || b==0
  | a,b,n+1 => a==0 || b==0 ||
    let p := before m a
    let q := before m b
    let l := zeroes m 0
    let h := full m ^^^ l
    separate m (p &&& l) (q &&& h) n && separate m (p &&& h) (q &&& l) n

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private theorem checked : ∀ i : Fin 14,
    let m := i.val+3
    let F := future m 20
    separate m F F 11 = true := by decide +kernel

variable {m a b p q k l n t s : Nat} {x : Row}

private theorem valid_mem {u : Nat} (low : 3 ≤ m) (size : u < 2^m)
    (eq : u.testBit (m-3) = (u.testBit (m-2) && u.testBit (m-1))) :
    (valid m).testBit u = true := by
  simp only [valid, Nat.testBit_xor, full_bit, decide_eq_true size,
    Nat.testBit_or, zeroes_bit (show m-3 < m by omega) size,
    zeroes_bit (show m-2 < m by omega) size,
    zeroes_bit (show m-1 < m by omega) size, eq]
  cases u.testBit (m-2) <;> cases u.testBit (m-1) <;> rfl

/-- Allowed states of the strip from the echo through the first
member of the equal pair just before the later guard. -/
private structure Flow (m : Nat) (u : Nat → Nat) : Prop where
  low : 3 ≤ m
  size : ∀ t, u t < 2^m
  mem : ∀ t, (valid m).testBit (u t) = true
  update : ∀ t, u (t+1) / 2 = driven (u t) true % 2^(m-1)

variable {u : Nat → Nat}

private theorem Flow.prev (f : Flow m u) (ok : a.testBit (u (t+1)) = true) :
    (before m a).testBit (u t) = true := by
  have len : 2^(m-1+1) = 2^m := by rw [show m-1+1 = m by have := f.low; omega]
  have size : u t < 2^(m-1+1) := by rw [len]; exact f.size _
  have half : u (t+1)/2 < 2^(m-1) := by
    rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ, len]
    exact f.size _
  rw [before, Nat.testBit_and, f.mem, Bool.and_true, compact_even _ (f.size _),
    Nat.testBit_shiftRight, show 1 + 2*u t = true.toNat + 2*u t by rfl, image_bit _ true size,
    ← f.update, compact_even _ half, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
  rcases (show 2*(u (t+1)/2) = u (t+1) ∨ 1+2*(u (t+1)/2) = u (t+1) by omega) with e | e
  · exact Or.inl (by rwa [e])
  · exact Or.inr (by rwa [e])

private theorem Flow.allowed (f : Flow m u) (n t : Nat) :
    (future m n).testBit (u t) = true := by
  induction n generalizing t with
  | zero => exact f.mem _
  | succ n ih => exact f.prev (ih _)

private theorem Flow.paired (f : Flow m u)
    (anti : ∀ t, (u (t+p)).testBit 0 = !(u t).testBit 0)
    (ha : a.testBit (u n) = true) (hb : b.testBit (u (n+p)) = true) :
    separate m a b n = false := by
  have nz {j A : Nat} (h : A.testBit j = true) : A ≠ 0 := by
    intro eq; rw [eq, Nat.zero_testBit] at h; contradiction
  induction n generalizing a b with
  | zero => simp [separate,nz ha,nz hb]
  | succ n ih =>
    rw [show n+1+p = n+p+1 by omega] at hb
    have ha' := f.prev ha
    have hb' := f.prev hb
    rw [separate]
    have pos : 0 < m := by have := f.low; omega
    cases low : (u n).testBit 0 with
    | false =>
      have left : (before m a &&& zeroes m 0).testBit (u n) = true := by
        rw [Nat.testBit_and, ha', zeroes_bit pos (f.size _), low]
        rfl
      have right : (before m b &&& (full m ^^^ zeroes m 0)).testBit (u (n+p)) = true := by
        rw [Nat.testBit_and, hb', Nat.testBit_xor, full_bit, decide_eq_true (f.size _),
          zeroes_bit pos (f.size _), anti, low]
        rfl
      simp [ih left right,nz ha,nz hb]
    | true =>
      have left : (before m a &&& (full m ^^^ zeroes m 0)).testBit (u n) = true := by
        rw [Nat.testBit_and, ha', Nat.testBit_xor, full_bit, decide_eq_true (f.size _),
          zeroes_bit pos (f.size _), low]
        rfl
      have right : (before m b &&& zeroes m 0).testBit (u (n+p)) = true := by
        rw [Nat.testBit_and, hb', zeroes_bit pos (f.size _), anti, low]
        rfl
      simp [ih left right,nz ha,nz hb]

private theorem Flow.long (f : Flow m u)
    (anti : ∀ t, (u (t+p)).testBit 0 = !(u t).testBit 0) : 17 ≤ m := by
  apply Nat.le_of_not_lt
  intro small
  have lo := f.low
  have test := checked ⟨m-3,by omega⟩
  change separate (m-3+3) (future (m-3+3) 20) (future (m-3+3) 20) 11 = true at test
  rw [show m-3+3=m by omega, f.paired anti (f.allowed _ _) (f.allowed _ _)] at test
  contradiction

/-- A settled low guard forces equal bits immediately to its left. -/
private theorem same (h : Tap x q l) (late : (l-1)*q ≤ t) :
    ray x t (l-3) = ray x t (l-2) := by
  have eq := h.guard (show (l-1)*q ≤ t+1 by omega)
  rw [advance, h.guard late, show (l : Int)-1-2 = l-3 by omega,
    show (l : Int)-1-1 = l-2 by omega] at eq
  exact (show ∀ a b : Bool, localRule a b false = false → a = b by decide) _ _ eq

/-- Equality at two consecutive ticks forces the AND constraint. -/
private theorem last (h : Tap x q l) (late : (l-1)*q ≤ t) :
    ray x t (l-5) = (ray x t (l-4) && ray x t (l-3)) := by
  have eq := same h (show (l-1)*q ≤ t+1 by omega)
  rw [advance, advance, show (l : Int)-3-2 = l-5 by omega,
    show (l : Int)-3-1 = l-4 by omega, show (l : Int)-2-2 = l-4 by omega,
    show (l : Int)-2-1 = l-3 by omega, ← same h late] at eq
  exact (show ∀ a b c : Bool,
    localRule a b c = localRule b c c → a = (b && c) by decide) _ _ _ eq

private theorem oppose (h : Tap x p k) (late : live p k < t) :
    ray x (t+p) (k+2) = !ray x t (k+2) := by
  cases t with
  | zero => omega
  | succ t =>
    rw [show t+1+p=t+p+1 by omega, echo h (by omega), echo h (by omega),
      h.flip t (by unfold live at late;omega)]

private theorem shifted (x : Row) (t : Nat) (i : Int) (m : Nat) :
    word (ray x (t+1)) (i+1) m = word (step (ray x t)) i m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [word, word, ih, advance, step, Int.add_sub_cancel, show i+1-2 = i-1 by omega]

private theorem strip (a : Tap x p k) (b : Tap x q l) (gap : k+4+m = l) (lo : 3 ≤ m)
    (ha : live p k < s) (hb : (l-1)*q ≤ s) :
    Flow m (fun t => word (ray x (s+t)) (k+2) m) := by
  refine ⟨lo, fun _ => short _ _ _, fun t => ?_, fun t => ?_⟩
  · apply valid_mem lo (short _ _ _)
    rw [word_bit _ _ (by omega), word_bit _ _ (by omega), word_bit _ _ (by omega),
      show (k : Int)+2+↑(m-3) = l-5 by omega,
      show (k : Int)+2+↑(m-2) = l-4 by omega,
      show (k : Int)+2+↑(m-1) = l-3 by omega, last b (by omega)]
  · have len : m-1+1 = m := by omega
    rw [← Nat.add_assoc, ← len, tail, shifted, show (k : Int)+2 = k+1+1 by omega,
      word_next, permanent a (by omega)]
    simp only [len, Nat.add_sub_cancel]

private theorem large (a : Tap x p k) (b : Tap x q l)
    (ha : live p k < s) (hb : (l-1)*q ≤ s) (base : k+7 ≤ l) :
    k+21 ≤ l := by
  let m := l-k-4
  have f := strip a b (show k+4+m = l by unfold m; omega)
    (show 3 ≤ m by unfold m; omega) ha hb
  have forced := f.long (p:=p) (fun t => by
    rw [word_bit _ _ (show 0 < m by unfold m; omega),
      word_bit _ _ (show 0 < m by unfold m; omega),
      Int.ofNat_zero, Int.add_zero, ← Nat.add_assoc, oppose a (by omega)])
  unfold m at forced
  omega

private theorem short_gap (a : Tap x p k) (b : Tap x q l)
    (ha : live p k < s) (hb : (l-1)*q ≤ s) (gap : k+5=l) : p%2 = 1 := by
  have alternate (t : Nat) (ht : s ≤ t) :
      ray x (t+1) (k+2) = !ray x t (k+2) := by
    have eq (u : Nat) (hu : s ≤ u) : ray x u (k+2) = ray x u (k+3) := by
      rw [show (k : Int)+2=l-3 by omega, show (k : Int)+3=l-2 by omega, same b (by omega)]
    rw [eq _ (by omega), advance, show (k : Int)+3-2=k+1 by omega,
      show (k : Int)+3-1=k+2 by omega, permanent a (by omega), ← eq _ ht]
    simp [localRule]
  have even (r : Nat) : ray x (s+2*r) (k+2) = ray x s (k+2) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show s+2*(r+1)=s+2*r+1+1 by omega, alternate _ (by omega),
        alternate _ (by omega), ih, Bool.not_not]
  apply Classical.byContradiction
  intro wrong
  have eq := oppose a ha
  rw [show s+p = s+2*(p/2) by omega, even] at eq
  simp at eq

/-- There is no tap gap strictly between 5 and 21. Even flip delays
also exclude 5, so every subsequent tap lies at least 21 sites away. -/
theorem dichotomy (a : Tap x p k) (b : Tap x q l) (ord : k < l) :
    (k+5 = l ∧ p%2 = 1) ∨ k+21 ≤ l := by
  let T := live p k + (l-1)*q + 1
  have ha : live p k < T := by unfold T; omega
  have hb : (l-1)*q ≤ T := by unfold T; omega
  have small := spacing a b ord
  by_cases gap : k+5 = l
  · exact Or.inl ⟨gap, short_gap a b ha hb gap⟩
  by_cases six : k+6 = l
  · have high (u : Nat) (hu : T ≤ u) : ray x u (k+2) = true := by
      have eq := last b (show (l-1)*q ≤ u by omega)
      rw [show (l : Int)-5 = k+1 by omega, show (l : Int)-4 = k+2 by omega,
        permanent a (by omega), eq_comm, Bool.and_eq_true] at eq
      exact eq.1
    have bad := oppose a ha
    rw [high _ (by omega), high _ (by omega)] at bad
    contradiction
  exact Or.inr (large a b ha hb (by omega))

theorem spacing_even (a : Tap x p k) (b : Tap x q l) (ord : k < l) (even : 2 ∣ p) :
    k+21 ≤ l := by
  rcases dichotomy a b ord with gap | gap
  · omega
  exact gap

/-- The single-site seed attains both minima. -/
theorem sharp : Tap Counter.one 1 3 ∧ Tap Counter.one 2 8 ∧ Tap Counter.one 4 29 := by
  have locations : Counter.tap 0 = 3 ∧ Counter.tap 1 = 8 ∧ Counter.tap 2 = 29 := by
    decide +kernel
  rw [← locations.1, ← locations.2.1, ← locations.2.2]
  exact ⟨Counter.clock 0, Counter.clock 1, Counter.clock 2⟩

private theorem early (root : Root x) (a : Tap x p k) : 3 ≤ k := by
  have pos := a.pos
  have guard := a.guard (Nat.le_succ ((k-1)*p))
  apply Nat.le_of_not_lt
  intro small
  rcases show k=1 ∨ k=2 by omega with eq | eq
  · rw [show (k : Int)-1 = 0 by omega, (root.after _).high] at guard
    contradiction
  rw [show (k : Int)-1 = 1 by omega, advance, (root.after _).blank _ (by decide),
    show (1:Int)-1=0 by decide, (root.after _).high] at guard
  contradiction

/-- A delay of 2^(n+1) forces the tap this far from the edge,
uniformly over every choice of the right exterior. -/
theorem depth (root : Root x) (a : Tap x (2^(n+1)) k) : 21*n+8 ≤ k := by
  induction n generalizing k with
  | zero =>
    obtain ⟨j,c⟩ := root.clocks (show 0 < 1 by decide)
    have first := early root c
    have gap := spacing c a (c.before a (by decide))
    omega
  | succ n ih =>
    obtain ⟨j,c⟩ := root.clocks (show 0 < 2^(n+1) from Nat.pow_pos (by decide))
    have prev := ih c
    have lt := c.before a (by rw [← Nat.mul_two, ← Nat.pow_succ]; exact Nat.dvd_refl _)
    have gap := spacing_even c a lt (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _)
    omega

/-- The sharper spacing gives a larger uniform saving in both center windows. -/
theorem windows (root : Root x) (n : Nat)
    (late : (5*2^(n+1)-1)*bound (2^(n+1)) + 4 ≤ 4*s) (v : Bool) :
    ∃ t ≥ s, 5*t + (if v then 231*n+78 else 63*n+9) ≤ (if v then 16 else 8)*s ∧
      run x t 0 = v := by
  let p := 2^(n+1)
  have hp : 2 ≤ p := by unfold p; rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega
  obtain ⟨j,h⟩ := root.clocks (show 0 < p by omega)
  have far := depth root h
  have len : j*p*5-j+4 ≤ 4*s := by
    have a := Nat.mul_le_mul_left (5*p-1) h.le
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm p j] at a
    change (5*p-1)*bound p + 4 ≤ 4*s at late
    omega
  have bigger := Nat.mul_le_mul_left j hp
  have eq : live p j = j*p+1 := by
    rw [live, ← Nat.succ_mul, show (j-1).succ = j by omega]
  obtain ⟨d,dl,bit⟩ := window (q:=s-j) (s:=s) (i:=0) h
    (by omega) (by omega) (by rw [eq]; omega) v
  refine ⟨s+d,by omega,?_,bit⟩
  cases v <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

end Rule30.Prize.TapSpacing
