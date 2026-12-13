import Rule30.Plan.Pinned

/-!
Linear deadlines for three stationary detectors. No tape format, pass
clock or source program is assumed. A pair of equal neighboring cells
limits how long a column to its right can stay high.
-/
namespace Rule30.Plan.ShortAlarm

def EqualPair (x : Row) (j : Int) := x j = x (j+1)

private theorem local_pair (a b c d e f g : Bool) (h : a = b) :
    localRule a b c = localRule b c d ∨ localRule b c d = localRule c d e ∨
    localRule c d e = localRule d e f ∨ localRule d e f = localRule e f g := by
  decide +revert

/-- Five consecutive alternating output bits require the two leftmost
bits of their input cone to be different. -/
theorem forward {x : Row} {j : Int} (pair : EqualPair x j) :
    ∃ k, j+1 ≤ k ∧ k ≤ j+4 ∧ EqualPair (step x) k := by
  rcases local_pair (x j) (x (j+1)) (x (j+2)) (x (j+3)) (x (j+4)) (x (j+5)) (x (j+6)) pair with
    a | a | a | a
  · exact ⟨j+1, by omega, by omega, by simpa [EqualPair, step, Int.sub_eq_add_neg, Int.add_assoc] using a⟩
  · exact ⟨j+2, by omega, by omega, by simpa [EqualPair, step, Int.sub_eq_add_neg, Int.add_assoc] using a⟩
  · exact ⟨j+3, by omega, by omega, by simpa [EqualPair, step, Int.sub_eq_add_neg, Int.add_assoc] using a⟩
  · exact ⟨j+4, by omega, by omega, by simpa [EqualPair, step, Int.sub_eq_add_neg, Int.add_assoc] using a⟩

theorem advance {x : Row} {j : Int} (pair : EqualPair x j) (s : Nat) :
    ∃ k, j+s ≤ k ∧ k ≤ j+4*s ∧ EqualPair (run x s) k := by
  induction s with
  | zero => exact ⟨j, by omega, by omega, pair⟩
  | succ s ih =>
    obtain ⟨k, lo, hi, h⟩ := ih
    obtain ⟨m, low, high, step⟩ := forward h
    exact ⟨m, by omega, by omega, step⟩

/-- A column high from 0 through n forces an alternating initial segment
of length n+1 ending at that site. -/
theorem stripe {x : Row} {i : Int} (n : Nat) (ones : ∀ t ≤ n, run x t i = true)
    (k : Int) (lo : i-n ≤ k) (hi : k < i) : ¬ EqualPair x k := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    have low (t : Nat) (ht : t+1 ≤ n) : run x t (i-1) = false := by
      have g := ones (t+1) ht
      simpa [run, step, localRule, ones t (by omega)] using g
    have prev (t : Nat) (ht : t+2 ≤ n) : run x t (i-2) = true := by
      have g := low (t+1) ht
      simpa [run, step, localRule, ones t (by omega), show i-1-1 = i-2 by omega] using g
    by_cases last : k = i-1
    · have a : x (i-1) = false := low 0 (by omega)
      have b : x i = true := ones 0 (by omega)
      simp [EqualPair, last, a, b]
    by_cases second : k = i-2
    · have a : x (i-1) = false := low 0 (by omega)
      have b : x (i-2) = true := prev 0 (by omega)
      simp [EqualPair, second, a, b, show i-2+1 = i-1 by omega]
    exact ih (n-2) (by omega) (i := i-2) (fun t ht => prev t (by omega)) (by omega) (by omega)

/-- A vertical pair of zero columns through time d forces zeros on
the entire initial interval of their cones. -/
theorem blank {x : Row} {i : Int} (d : Nat)
    (zeros : ∀ t ≤ d, run x t i = false ∧ run x t (i+1) = false)
    (k : Int) (lo : i-d ≤ k) (hi : k ≤ i+1+d) : x k = false := by
  induction d generalizing i with
  | zero =>
    rcases show k = i ∨ k = i+1 by omega with rfl | rfl
    · exact (zeros 0 (by omega)).1
    · exact (zeros 0 (by omega)).2
  | succ d ih =>
    by_cases left : k ≤ i
    · apply ih (i := i-1) _ (by omega) (by omega)
      intro t ht
      obtain ⟨a,b⟩ := zeros t (by omega)
      constructor
      · simpa [run, step, localRule, a, b] using (zeros (t+1) (by omega)).1
      · simpa using a
    · apply ih (i := i+1) _ (by omega) (by omega)
      intro t ht
      obtain ⟨a,b⟩ := zeros t (by omega)
      refine ⟨b, ?_⟩
      simpa [run, step, localRule, a, b] using (zeros (t+1) (by omega)).2

/-- A supply of equal pairs far enough to the left, within a fixed
distance d of each requested position. -/
def Supply (x : Row) (i : Int) (d : Nat) :=
  ∀ s : Nat, ∃ j, i-(d+4*s : Nat) ≤ j ∧ j < i-4*s ∧ EqualPair x j

theorem interrupt {x : Row} {i : Int} {d : Nat} (supply : Supply x i d) (s : Nat) :
    ¬ ∀ t, s ≤ t → t ≤ d+4*s → run x t i = true := by
  intro ones
  obtain ⟨j, lo, hi, pair⟩ := supply s
  obtain ⟨k, a, b, eq⟩ := advance pair s
  have high (u : Nat) (hu : u ≤ d+3*s) : run (run x s) u i = true := by
    rw [← run_add]
    exact ones _ (by omega) (by omega)
  exact stripe _ high k (by omega) (by omega) eq

variable {x : Row} {i : Int} {d : Nat}

def Nearby (x : Row) (i : Int) (d : Nat) :=
  ∃ k, i-d ≤ k ∧ k ≤ i+1+d ∧ x k = true

theorem low (supply : Supply x i d) : ∃ t ≤ d, run x t i = false := by
  apply Classical.byContradiction
  intro missed
  apply interrupt supply 0
  intro t _ hi
  cases h : run x t i with
  | false => exact False.elim (missed ⟨t, by omega, h⟩)
  | true => rfl

/-- If i stayed low, its right neighbor could rise but never fall.
It cannot stay high long either, which forces a blank initial interval. -/
theorem high (supply : Supply x (i+1) d) (near : Nearby x i d) :
    ∃ t ≤ 5*d, run x t i = true := by
  apply Classical.byContradiction
  intro missed
  have off (t : Nat) (ht : t ≤ 5*d) : run x t i = false := by
    cases h : run x t i with
    | true => exact False.elim (missed ⟨t, ht, h⟩)
    | false => rfl
  have both (s : Nat) (hs : s ≤ d) : run x s i = false ∧ run x s (i+1) = false := by
    refine ⟨off s (by omega), ?_⟩
    cases h : run x s (i+1) with
    | false => rfl
    | true =>
      exfalso
      apply interrupt supply s
      intro t lo ht
      induction lo with
      | refl => exact h
      | @step t st ih => simp [run, step, localRule, off t (by omega), ih (by omega)]
  obtain ⟨k, a, b, yes⟩ := near
  exact Bool.false_ne_true ((blank d both k a b).symm.trans yes)

/-- Until the pattern 11 occurs, a high right cell must stay high.
Witness that high by tick 5*d, then force a change by tick 21*d. -/
theorem adjacent (supply : Supply x (i+1) d) (right : Supply x (i+1+1) d)
    (near : Nearby x (i+1) d) :
    ∃ t ≤ 21*d, run x t i = true ∧ run x t (i+1) = true := by
  obtain ⟨s, hs, on⟩ := high right near
  apply Classical.byContradiction
  intro missed
  apply interrupt supply s
  intro t st ht
  induction st with
  | refl => exact on
  | @step t st ih =>
    have one := ih (by omega)
    cases h : run x t i with
    | true => exact False.elim (missed ⟨t, by omega, h, one⟩)
    | false => simp [run, step, localRule, h, one]

section Encoding

variable (e : Encoding) (w : List Bool)

/-- A radius including the finite patch and one copy of both periods,
with two extra cells for the neighbors used in the proof. -/
def radius (i : Int) : Nat :=
  (i - e.start w).natAbs + e.left.bits.length + (e.data w).length + e.right.bits.length + 2

private theorem left_at (n : Nat) :
    e.row w (e.start w - 1 - n) = e.left.read n := by
  rw [Encoding.row, if_pos (by omega), show (e.start w - (e.start w - 1 - n) - 1).toNat = n by omega]

private theorem right_at (n : Nat) :
    e.row w (e.start w + (e.data w).length + n) = e.right.read n := by
  rw [Encoding.row, if_neg (by omega), show (e.start w + (e.data w).length + n - e.start w).toNat =
      (e.data w).length + n by omega, dif_neg (by omega), Nat.add_sub_cancel_left]

private theorem find_one (nonempty : ∃ k, e.row w k = true) :
    ∃ k, e.start w - e.left.bits.length ≤ k ∧
      k < e.start w + (e.data w).length + e.right.bits.length ∧ e.row w k = true := by
  obtain ⟨k, hk⟩ := nonempty
  by_cases left : k < e.start w
  · let n := (e.start w - 1 - k).toNat
    have small := Nat.mod_lt n e.left.positive
    refine ⟨e.start w - 1 - (n % e.left.bits.length : Nat), by omega, by omega, ?_⟩
    rw [show k = e.start w - 1 - n by unfold n; omega, left_at] at hk
    rw [left_at]
    simpa [Period.read] using hk
  by_cases right : e.start w + (e.data w).length ≤ k
  · let n := (k - e.start w - (e.data w).length).toNat
    have small := Nat.mod_lt n e.right.positive
    refine ⟨e.start w + (e.data w).length + (n % e.right.bits.length : Nat), by omega, by omega, ?_⟩
    rw [show k = e.start w + (e.data w).length + n by unfold n; omega, right_at] at hk
    rw [right_at]
    simpa [Period.read] using hk
  exact ⟨k, by omega, by omega, hk⟩

private theorem close (nonempty : ∃ k, e.row w k = true) (j : Int) (lo : i ≤ j) (hi : j ≤ i+1) :
    Nearby (e.row w) j (radius e w i) := by
  obtain ⟨k, a, b, hk⟩ := find_one e w nonempty
  unfold radius
  exact ⟨k, by omega, by omega, hk⟩

def Broken (p : Period) := ∃ n < p.bits.length, p.read (n+1) = p.read n

private theorem shift_left {k : Int} (hk : k < e.start w) :
    e.row w (k - e.left.bits.length) = e.row w k := by
  rw [Encoding.row, Encoding.row, if_pos (by omega), if_pos hk,
    show (e.start w - (k - e.left.bits.length) - 1).toNat =
      (e.start w - k - 1).toNat + e.left.bits.length by omega]
  simp [Period.read, Nat.add_mod_right]

/-- Every full copy of a nonalternating left period contains an equal
pair starting in it, including the pair across the seam. -/
private theorem recurring (bad : Broken e.left) (n : Nat) :
    let r := e.start w - 1 - n
    ∃ j, r - e.left.bits.length ≤ j ∧ j < r ∧ EqualPair (e.row w) j := by
  induction n with
  | zero =>
    obtain ⟨k, hk, eq⟩ := bad
    refine ⟨e.start w - 1 - ↑(k+1), by omega, by omega, ?_⟩
    rw [EqualPair, left_at, show e.start w - 1 - ↑(k+1) + 1 = e.start w - 1 - k by omega,
      left_at, eq]
  | succ n ih =>
    obtain ⟨k, a, b, eq⟩ := ih
    by_cases last : k = e.start w - 1 - n - 1
    · have pos := e.left.positive
      refine ⟨k-e.left.bits.length, by omega, by omega, ?_⟩
      rw [EqualPair, shift_left e w (by omega),
        show k-e.left.bits.length+1 = k+1-e.left.bits.length by omega,
        shift_left e w (by omega)]
      exact eq
    · exact ⟨k, by omega, by omega, eq⟩

private theorem supply (bad : Broken e.left) (j : Int) (lo : i ≤ j) (hi : j ≤ i+2) :
    Supply (e.row w) j (radius e w i) := by
  intro s
  obtain ⟨k, a, b, pair⟩ := recurring e w bad (e.start w - 1 - j + 4*s).toNat
  have := e.right.positive
  unfold radius
  exact ⟨k, by omega, by omega, pair⟩

/-- Every nonzero configuration with a nonalternating periodic left tail
visits 11 at every pair of adjacent sites, with a linear deadline. -/
theorem eleven (i : Int) (bad : Broken e.left) (nonempty : ∃ k, e.row w k = true) :
    ∃ t ≤ 21 * radius e w i, run (e.row w) t i = true ∧ run (e.row w) t (i+1) = true := by
  apply adjacent
  · exact supply e w bad _ (by omega) (by omega)
  · exact supply e w bad _ (by omega) (by omega)
  · exact close e w nonempty _ (by omega) (by omega)

/-- Also handles nonminimal representations of an alternating period. -/
theorem pin (alt : ¬ Broken e.left) :
    ∃ j, e.start w - 2 ≤ j ∧ Pinned.Held (e.row w) j := by
  have flips (n : Nat) : e.left.read (n+1) = !e.left.read n := by
    have diff : e.left.read (n+1) ≠ e.left.read n := by
      intro eq
      apply alt
      refine ⟨n%e.left.bits.length, Nat.mod_lt _ e.left.positive, ?_⟩
      simpa [Period.read, Nat.mod_add_mod] using eq
    cases a : e.left.read n <;> cases b : e.left.read (n+1) <;> simp_all
  have flip (k : Int) (hk : k < e.start w) : e.row w (k-1) = !e.row w k := by
    rw [Encoding.row, Encoding.row, if_pos (by omega), if_pos hk,
      show (e.start w - (k-1) - 1).toNat = (e.start w - k - 1).toNat + 1 by omega, flips]
  cases bit : e.left.read 0 with
  | true =>
    refine ⟨e.start w - 1, by omega, Pinned.pin_of_alternating ⟨?_, fun k h => flip k (by omega)⟩⟩
    simpa [bit] using left_at e w 0
  | false =>
    refine ⟨e.start w - 2, by omega, Pinned.pin_of_alternating ⟨?_, fun k h => flip k (by omega)⟩⟩
    rw [show e.start w - 2 = e.start w - 1 - 1 by omega, flip _ (by omega)]
    have h := left_at e w 0
    simp [bit] at h
    simp [h]

private theorem singleton {a : Bool} {det : Detector} (h : det.pattern = [a])
    (hit : x det.start = a) : det.fires x := by
  rcases det with ⟨i,p,ne⟩
  change p = [a] at h
  subst p
  intro j
  have zero : j.val = 0 := by have lt : j.val < 1 := j.isLt; omega
  simpa [List.get_eq_getElem, zero] using hit

private theorem double {det : Detector} (h : det.pattern = [true,true])
    (hit : x det.start = true ∧ x (det.start+1) = true) : det.fires x := by
  rcases det with ⟨i,p,ne⟩
  change p = [true,true] at h
  subst p
  change ∀ j : Fin 2, _
  rw [Fin.forall_fin_two]
  simpa using hit

theorem fixed_zero (h : ¬ ∃ k, x k = true) (t : Nat) : run x t = x := by
  have zero (k : Int) : x k = false := by
    cases e : x k with
    | true => exact False.elim (h ⟨k,e⟩)
    | false => rfl
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih]
    funext k
    simp [step, localRule, zero]

/-- A finite test for every patch between any two periodic tails.
Time zero and the right endpoint are included. -/
theorem bounded (det : Detector)
    (short : det.pattern = [false] ∨ det.pattern = [true] ∨ det.pattern = [true,true]) :
    det.eventually (e.row w) ↔
      ∃ t ≤ 21 * radius e w det.start, det.fires (run (e.row w) t) := by
  constructor
  · intro fires
    by_cases bad : Broken e.left
    · by_cases nonempty : ∃ k, e.row w k = true
      · rcases short with zero | one | two
        · obtain ⟨t, ht, hit⟩ := low (supply e w bad det.start (i := det.start) (by omega) (by omega))
          exact ⟨t, by omega, singleton zero hit⟩
        · obtain ⟨t, ht, hit⟩ := high (supply e w bad (det.start+1) (i := det.start)
            (by omega) (by omega)) (close e w nonempty _ (by omega) (by omega))
          exact ⟨t, by omega, singleton one hit⟩
        · obtain ⟨t, ht, hit⟩ := eleven e w det.start bad nonempty
          exact ⟨t, ht, double two hit⟩
      · obtain ⟨t, hit⟩ := fires
        rw [fixed_zero nonempty] at hit
        exact ⟨0, Nat.zero_le _, hit⟩
    · obtain ⟨i, lo, held⟩ := pin e w bad
      have len : det.pattern.length ≤ 2 := by rcases short with h | h | h <;> simp [h]
      have cover : det.start + det.pattern.length ≤ i + 2*(radius e w det.start : Int) + 1 := by
        unfold radius; omega
      obtain ⟨t, ht, hit⟩ := (Pinned.bounded det _ i 0 _ held cover).mp fires
      exact ⟨t, by omega, hit⟩
  · rintro ⟨t, _, hit⟩
    exact ⟨t, hit⟩

end Encoding
end Rule30.Plan.ShortAlarm
