import Rule30.PrizeCone

/-!
A stronger exponent for the number of high sites near a high center.

Consider seven consecutive blocks of length h = 2d. After d ticks,
inspect six length-h blocks shifted by d sites. Each output block is
empty when both of its parents are empty and occupied when exactly one
parent is occupied. Both outcomes are allowed for two occupied parents.

A finite inequality for these block occupancies combines translated
copies of the halving argument. In addition to the current weights, two
nonnegative functions of six bits account for the horizontal shift and
the shift into the future. Summing over any rectangle gives a cost of
24/17 per halving instead of 3/2. This is uniform in the block length.
-/

namespace Rule30.Prize.Cone.Growth

private def valid (a b u : Bool) := ((a || b) || !u) && ((a == b) || u)

private def code (a b c d e f : Bool) : Nat :=
  a.toNat + 2*(b.toNat + 2*(c.toNat + 2*(d.toNat + 2*(e.toNat + 2*f.toNat))))

-- Two bits and five bits per entry respectively. The leftmost site
-- supplies the least significant bit of the six-bit table index.
private def P (a b c d e f : Bool) : Nat :=
  (0x400000010100000040000001810e0000 >>> (2*code a b c d e f)) % 4

private def Q (a b c d e f : Bool) : Nat :=
  (0x3ad6c739ab6b9ac73905539ce739ab6b9ac42060539cf739cc6b9cf739056c631745ab6b9ac42060 >>> (5*code a b c d e f)) % 32

private def fine (a b c d e f g : Bool) :=
  3*(a || b).toNat + 5*(b || c).toNat + 7*(c || d).toNat +
  6*(d || e).toNat + 3*(f || g).toNat

private def wide (a b c d e f g : Bool) :=
  3*((a || b) || (c || d)).toNat + 5*((b || c) || (d || e)).toNat +
  6*((c || d) || (e || f)).toNat + 3*((d || e) || (f || g)).toNat

set_option maxHeartbeats 6000000 in
private theorem check : ∀ a b c d e f g u v w x y z : Bool,
    valid a b u → valid b c v → valid c d w →
    valid d e x → valid e f y → valid f g z →
    P a b c d e f + Q a b c d e f ≤ fine a b c d e f g ∧
    wide a b c d e f g ≤ fine a b c d e f g - (P a b c d e f + Q a b c d e f) +
      P b c d e f g + Q u v w x y z := by decide +kernel

private def flag (x : Row) (h t : Nat) (j : Int) :=
  decide (occupancy x h t j = 1)

private theorem flag_val (x : Row) (h t : Nat) (j : Int) :
    (flag x h t j).toNat = occupancy x h t j := by
  unfold flag occupancy
  rcases lit_cases (run x t) j h with eq|eq <;> rw [eq] <;> decide

private theorem merge (x : Row) (h t : Nat) (j : Int) :
    (flag x h t j || flag x h t (j+h)) = flag x (2*h) t j := by
  apply Bool.eq_iff_iff.mpr
  simp only [flag,occupancy,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (left|right)
    · obtain ⟨a,lo,hi,on_⟩ := witness left
      exact lit_of lo (by omega) on_
    obtain ⟨a,lo,hi,on_⟩ := witness right
    exact lit_of (by omega) (by omega) on_
  intro yes
  obtain ⟨a,lo,hi,on_⟩ := witness yes
  by_cases side : a < j+h
  · exact Or.inl (lit_of lo side on_)
  exact Or.inr (lit_of (by omega) (by omega) on_)

/-- The only constraints on adjacent input blocks needed by the proof. -/
private theorem block (x : Row) (d t : Nat) (j : Int) :
    valid (flag x (2*d) t j) (flag x (2*d) t (j+↑(2*d)))
      (flag x (2*d) (t+d) (j+d)) := by
  have limit := halve (run x t) j d
  have h : 2*(flag x (4*d) t j).toNat ≤ (flag x (2*d) t j).toNat +
      (flag x (2*d) t (j+↑(2*d))).toNat + (flag x (2*d) (t+d) (j+d)).toNat := by
    simp only [flag_val,occupancy,run_add]
    simpa only [Int.natCast_mul] using limit
  rw [show 4*d=2*(2*d) by omega,← merge] at h
  have clear : flag x (2*d) (t+d) (j+d) = true →
      (flag x (2*d) t j || flag x (2*d) t (j+↑(2*d))) = true := by
    rw [merge]
    simp only [flag,occupancy,decide_eq_true_eq]
    intro yes
    obtain ⟨a,lo,hi,on_⟩ := witness yes
    obtain ⟨p,l,r,hit⟩ := ancestor on_ 0 (Nat.zero_le _)
    exact lit_of (by omega) (by omega) hit
  revert clear
  generalize flag x (2*d) t j = a at *
  generalize flag x (2*d) t (j+↑(2*d)) = b at *
  generalize flag x (2*d) (t+d) (j+d) = c at *
  revert h
  cases a <;> cases b <;> cases c <;> decide


private def window (x : Row) (h t : Nat) (j : Int) (n : Nat) :=
  flag x h t (j+↑(n*h))

private theorem next (x : Row) (h t : Nat) (j : Int) (n : Nat) :
    window x h t j (n+1) = flag x h t (j+↑(n*h)+h) := by
  unfold window
  rw [Nat.succ_mul,Int.natCast_add,Int.add_assoc]

private theorem two (x : Row) (h t : Nat) (j : Int) (n : Nat) :
    (window x h t j n || window x h t j (n+1)) = flag x (2*h) t (j+↑(n*h)) := by
  rw [next,← merge]
  rfl

private theorem four (x : Row) (h t : Nat) (j : Int) (n : Nat) :
    ((window x h t j n || window x h t j (n+1)) ||
      (window x h t j (n+2) || window x h t j (n+3))) =
    flag x (4*h) t (j+↑(n*h)) := by
  rw [two,two,show 4*h=2*(2*h) by omega,← merge x (2*h),
    Nat.add_mul,Int.natCast_add,Int.add_assoc]

private def fund (x : Row) (h t : Nat) (j : Int) :=
  let f := occupancy x (2*h) t
  3*f (j+↑(0*h)) + 5*f (j+↑(1*h)) + 7*f (j+↑(2*h)) + 6*f (j+↑(3*h)) + 3*f (j+↑(5*h))

private def cost (x : Row) (h t : Nat) (j : Int) :=
  let f := occupancy x (4*h) t
  3*f (j+↑(0*h)) + 5*f (j+↑(1*h)) + 6*f (j+↑(2*h)) + 3*f (j+↑(3*h))

private def across (x : Row) (h t : Nat) (j : Int) :=
  let a := window x h t j
  P (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)

private def later (x : Row) (h t : Nat) (j : Int) :=
  let a := window x h t j
  Q (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)

private def rest (x : Row) (h t : Nat) (j : Int) :=
  fund x h t j - (across x h t j + later x h t j)

/-- Each translated fine sum has enough to supply two shifts and a
nonnegative remainder. Each translated coarse sum is at most that
remainder together with the incoming amounts from these two shifts. -/
private theorem local_sum (x : Row) (d t : Nat) (j : Int) :
    let h := 2*d
    rest x h t j + across x h t j + later x h t j = fund x h t j ∧
    cost x h t j ≤ rest x h t j + across x h t (j+h) + later x h (t+d) (j+d) := by
  let h := 2*d
  let a := window x h t j
  let b := window x h (t+d) (j+d)
  have ok (n : Nat) : valid (a n) (a (n+1)) (b n) := by
    unfold a b
    rw [next]
    unfold window
    rw [show j+↑d+↑(n*h)=j+↑(n*h)+↑d by omega]
    exact block x d t _
  have hit := check _ _ _ _ _ _ _ _ _ _ _ _ _
    (ok 0) (ok 1) (ok 2) (ok 3) (ok 4) (ok 5)
  have paid : fine (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) = fund x h t j := by
    unfold fine a
    rw [two x h t j 0,two x h t j 1,two x h t j 2,two x h t j 3,two x h t j 5]
    simp only [flag_val,fund]
  have due : wide (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) = cost x h t j := by
    unfold wide a
    rw [four x h t j 0,four x h t j 1,four x h t j 2,four x h t j 3]
    simp only [flag_val,cost]
  have shift (n : Nat) : a (n+1) = window x h t (j+h) n := by
    unfold a
    rw [next]
    unfold window
    rw [show j+↑(n*h)+↑h=j+↑h+↑(n*h) by omega]
  have moved : P (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) = across x h t (j+h) := by
    rw [shift 0,shift 1,shift 2,shift 3,shift 4,shift 5]
    rfl
  rw [paid,due,moved] at hit
  refine ⟨?_,hit.2⟩
  dsimp only [rest]
  rw [Nat.add_assoc]
  exact Nat.sub_add_cancel hit.1


variable {T U V u v : Nat} {z : Int}

/-- Inclusion of rectangles with unrestricted integer left endpoints. -/
theorem inset (f : Nat → Int → Nat) {T' : Nat} {z' : Int}
    (t₀ : T' ≤ T) (t₁ : T+u ≤ T'+U) (j₀ : z' ≤ z) (j₁ : z+v ≤ z'+V) :
    box f T z u v ≤ box f T' z' U V := by
  apply sub_sum (r:=T-T') (by omega)
  intro a _
  apply sub_sum (r:=(z-z').toNat) (by omega)
  intro b _
  dsimp only
  rw [show T'+(T-T'+a)=T+a by omega,show z'+↑((z-z').toNat+b)=z+↑b by omega]
  exact Nat.le_refl _

private theorem translate (f : Nat → Int → Nat) (s T : Nat) (z : Int) (u v : Nat) :
    box (fun t j => f t (j+s)) T z u v = box f T (z+s) u v := by
  unfold box
  apply congrArg (fun g => sum g u)
  funext a
  apply congrArg (fun g => sum g v)
  funext b
  dsimp only
  rw [show z+↑b+↑s=z+↑s+↑b by omega]

private theorem redistribute (x : Row) (d T : Nat) (z : Int) (u v : Nat) :
    box (cost x (2*d)) T z u v ≤ box (fund x (2*d)) T z (u+d) (v+2*d) := by
  let h := 2*d
  have pay : box (cost x h) T z u v ≤
      box (fun t j => rest x h t j + across x h (t+0) (j+h) + later x h (t+d) (j+d))
        T z u v := box_mono (fun t j => (local_sum x d t j).2)
  have paid : box (fun t j => rest x h t j + across x h t j + later x h t j)
        T z (u+d) (v+h) ≤ box (fund x h) T z (u+d) (v+h) :=
    box_mono (fun t j => Nat.le_of_eq (local_sum x d t j).1)
  rw [box_add,box_add] at pay paid
  apply Nat.le_trans pay
  apply Nat.le_trans _ paid
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact inset _ (by omega) (by omega) (by omega) (by omega)
    · exact offset _ 0 h (by omega) (by omega)
  · exact offset _ d d (by omega) (by unfold h;omega)

private theorem lower (x : Row) (h T : Nat) (z : Int) (u v : Nat) :
    17 * box (occupancy x (4*h)) T z u v ≤ box (cost x h) T (z-3*h) u (v+3*h) := by
  let f := occupancy x (4*h)
  have part (s : Nat) (le : s ≤ 3*h) : box f T z u v ≤
      box (fun t j => f t (j+s)) T (z-3*h) u (v+3*h) := by
    rw [translate]
    exact inset _ (by omega) (by omega) (by omega) (by omega)
  have p₀ := part (0*h) (by omega)
  have p₁ := part (1*h) (by omega)
  have p₂ := part (2*h) (by omega)
  have p₃ := part (3*h) (by omega)
  change _ ≤ box (fun t j => 3*f t (j+↑(0*h)) + 5*f t (j+↑(1*h)) +
    6*f t (j+↑(2*h)) + 3*f t (j+↑(3*h))) _ _ _ _
  rw [box_add,box_add,box_add,box_scale,box_scale,box_scale,box_scale]
  change 17*box f T z u v ≤ _
  omega

private theorem upper (x : Row) (h T : Nat) (z : Int) (u v : Nat) :
    box (fund x h) T z u v ≤ 24 * box (occupancy x (2*h)) T z u (v+5*h) := by
  let f := occupancy x (2*h)
  have part (s : Nat) (le : s ≤ 5*h) :
      box (fun t j => f t (j+s)) T z u v ≤ box f T z u (v+5*h) :=
    offset f 0 s (by omega) (by omega)
  have p₀ := part (0*h) (by omega)
  have p₁ := part (1*h) (by omega)
  have p₂ := part (2*h) (by omega)
  have p₃ := part (3*h) (by omega)
  have p₅ := part (5*h) (by omega)
  change box (fun t j => 3*f t (j+↑(0*h)) + 5*f t (j+↑(1*h)) + 7*f t (j+↑(2*h)) +
    6*f t (j+↑(3*h)) + 3*f t (j+↑(5*h))) _ _ _ _ ≤ _
  rw [box_add,box_add,box_add,box_add,box_scale,box_scale,box_scale,box_scale,box_scale]
  change _ ≤ 24*box f T z u (v+5*h)
  omega

/-- A uniform 24/17 bound on the cost of halving the block width. -/
theorem scale (x : Row) (T : Nat) (z : Int) (u v d : Nat) :
    17 * box (occupancy x (8*d)) T z u v ≤
      24 * box (occupancy x (4*d)) T (z-6*d) (u+d) (v+18*d) := by
  have h := Nat.le_trans (lower x (2*d) T z u v)
    (Nat.le_trans (redistribute x d T _ _ _) (upper x (2*d) T _ _ _))
  rw [show 4*(2*d)=8*d by omega,show 2*(2*d)=4*d by omega,
    show z-3*↑(2*d)=z-6*d by omega,show v+3*(2*d)+2*d+5*(2*d)=v+18*d by omega] at h
  exact h


/-- Iterated halving with a geometric sum of margins. -/
theorem scales (x : Row) (T : Nat) (z : Int) (u v k : Nat) :
    17^k * box (occupancy x (4*2^k)) T z u v ≤
      24^k * (3 * box (high x) T (z-6*2^k) (u+2*2^k) (v+18*2^k)) := by
  induction k generalizing z u v with
  | zero =>
    have start := Cone.scales x T z u v 1
    have fit : box (high x) T z (u+2) (v+4) ≤
        box (high x) T (z-6) (u+2) (v+18) := inset _ (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.pow_one,show 2*2=4 by rfl] at start
    simp only [Nat.pow_zero,Nat.mul_one,Nat.one_mul,Int.pow_zero,Int.mul_one]
    omega
  | succ k ih =>
    have first := Nat.mul_le_mul_left (17^k) (scale x T z u v (2^k))
    have more := ih (z-6*↑(2^k:Nat)) (u+2^k) (v+18*2^k)
    simp only [Int.natCast_pow,show ((2:Nat):Int)=2 by rfl] at first more
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Int.pow_succ,
      show 4*(2^k*2) = 8*2^k by omega,Nat.mul_assoc (17^k)]
    apply Nat.le_trans first
    rw [Nat.mul_left_comm (17^k) 24,Nat.mul_comm _ 24,Nat.mul_assoc 24]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans more
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    exact inset _ (by omega) (by omega) (by omega) (by omega)

variable {x : Row} {q k S : Nat} {i : Int}

/-- Any high apex certifies at least (8/3)(17/6)^k high sites in the
indicated 4q by 26q rectangle. The exponent log₂(17/6) exceeds 3/2. -/
theorem around_high (size : q = 2^k) (on_ : run x (T+2*q) i = true) :
    8*17^k ≤ 3*6^k * box (high x) T (i-12*q+1) (4*q) (26*q) := by
  have base := coarse on_
  rw [show 2*(2*q)=4*q by omega,show 4*(2*q)=8*q by omega,
    show i-3*↑(2*q)+1=i-6*q+1 by omega] at base
  have times := scales x T (i-6*q+1) (2*q) (8*q) k
  have intSize : (q : Int) = 2^k := by rw [size,Int.natCast_pow];rfl
  rw [← size,← intSize,show i-6*↑q+1-6*q=i-12*q+1 by omega,
    show 2*q+2*q=4*q by omega,show 8*q+18*q=26*q by omega] at times
  have h := Nat.le_trans (Nat.mul_le_mul_left (17^k) base) times
  have square : q*q = 4^k := by rw [size,← Nat.mul_pow]
  have factor : 24^k = 4^k*6^k := by rw [← Nat.mul_pow]
  have area : (2*q)*(4*q)=4^k*8 := by
    rw [Nat.mul_mul_mul_comm, square, Nat.mul_comm]
  rw [area,factor,Nat.mul_left_comm (17^k) (4^k),Nat.mul_comm (17^k) 8,
    Nat.mul_assoc (4^k),Nat.mul_left_comm (6^k) 3,← Nat.mul_assoc 3] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

/-- A purely integer comparison with the three-halves exponent.
Squaring the ratio gives 289 / 36 strictly greater than eight. -/
theorem power_bound : 8^k * (6^k * 6^k) ≤ 17^k * 17^k := by
  rw [← Nat.mul_pow,← Nat.mul_pow,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _


/-- The 26q+4 sites include both endpoints of every spatial pair. -/
structure Rich (x : Row) (i : Int) (T q k : Nat) : Prop where
  apex : run x (T+1+2*q) i = true
  ones : 8*17^k ≤ 3*6^k * box (high x) T (i-12*q-1) (4*q+1) (26*q+4)
  zeros : (4*q)*(26*q+3) ≤ 3 * box (low x) T (i-12*q-1) (4*q+1) (26*q+4)
  pairs : ∀ b, 8*17^k ≤ 15*6^k * box (pair x b) T (i-12*q-1) (4*q+1) (26*q+3)

theorem rich (size : q = 2^k) (on_ : run x (T+1+2*q) i = true) : Rich x i T q k := by
  have highBox := around_high size on_
  refine ⟨on_,?_,?_,?_⟩
  · apply Nat.le_trans highBox
    apply Nat.mul_le_mul_left
    exact inset _ (by omega) (by omega) (by omega) (by omega)
  · simpa only [Nat.add_sub_cancel,show 26*q+4-1=26*q+3 by omega] using
      lows x T (i-12*q-1) (4*q+1) (26*q+4)
  · intro b
    rw [show i-12*↑q+1=i-12*↑q-1+2 by omega] at highBox
    have h := Nat.mul_le_mul_left (3*6^k) (pair_count x b T (i-12*q-1) (4*q) (26*q))
    rw [← Nat.mul_assoc,Nat.mul_right_comm 3 (6^k) 5,show 3*5=15 by rfl] at h
    exact Nat.le_trans highBox h

/-- A fixed-seed rectangle containing at least (8/3)(17/6)^k high
sites and (8/15)(17/6)^k spatial jumps of each orientation. -/
theorem center_rectangle (size : q = 2^k) (large : 28*q ≤ S) :
    ∃ T, S ≤ T ∧ T+18*q+2 ≤ 4*S ∧ Rich Counter.one 0 T q k := by
  have pos : 0 < q := by rw [size];exact Nat.two_pow_pos k
  obtain ⟨t,lo,hi,on_⟩ := Center.Windows.one_by Center.single (s:=S+1+2*q) (by omega)
  refine ⟨t-(1+2*q),by omega,by omega,rich size ?_⟩
  rwa [show t-(1+2*q)+1+2*q=t by omega]

/-- Every site of that rectangle lies in the intersection of the
forward cone of the seed and the past cone of the center at 4S. -/
theorem inside (pos : 0 < q) (large : 28*q ≤ S) (start : S ≤ T)
    (stop : T+18*q+2 ≤ 4*S) {t : Nat} (time : T ≤ t) (last : t ≤ T+4*q)
    (left : -12*↑q-1 ≤ i) (right : i ≤ 14*↑q+2) :
    i.natAbs ≤ t ∧ i.natAbs+t ≤ 4*S := by omega

/-- A simple polynomial consequence, avoiding logarithms or real powers. -/
theorem square_count {a n : Nat} (size : q = 2^k) (count : 8*17^k ≤ a*6^k*n) :
    64*(q*q*q) ≤ (a*n)*(a*n) := by
  have cube : q*q*q = 8^k := by rw [size,← Nat.mul_pow,← Nat.mul_pow]
  rw [Nat.mul_right_comm] at count
  have both := Nat.mul_le_mul count count
  rw [Nat.mul_mul_mul_comm 8,Nat.mul_mul_mul_comm (a*n)] at both
  rw [cube]
  have pos : 0 < 6^k*6^k := Nat.mul_pos
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_comm _ (64*_ ), Nat.mul_comm _ (a*n*(a*n)),Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left 64 power_bound) both

end Rule30.Prize.Cone.Growth
