import Rule30.Counter

/-! Prepare a finite seed whose two moving edges both carry the full
message. The space between them is unrestricted. -/
namespace Rule30.Fanout
open Carrier Counter Clock

def width : Nat → Nat
  | 0 => 1
  | n+1 => tap n + 1

theorem tap_lt {i n : Nat} (hi : i < n) : tap i < width n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [width]
    by_cases e : i = n
    · subst i; exact Nat.lt_succ_self _
    have := increasing (show i < n by omega)
    omega

theorem room (n : Nat) : n < width n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => exact Nat.succ_lt_succ (clock 0).pos
    | succ n =>
      rw [width] at ih ⊢
      have h : tap n < tap (n+1) := increasing (Nat.lt_succ_self n)
      omega

def phase (w : List Bool) := start w.length + dial (start w.length) w w.length

/-- Truncate exactly after the last tap. Both exterior periods are blank. -/
def encoding : Encoding where
  start _ := 0
  data w :=
    let bits := orbit (phase w)
    List.ofFn fun i : Fin (width w.length) => bits.testBit i.val
  left := ⟨[false], by decide⟩
  right := ⟨[false], by decide⟩

def seed (w : List Bool) := encoding.row w

variable (w : List Bool)

theorem inside (j : Nat) (hj : j < width w.length) :
    seed w j = read (phase w) j := by
  simp [seed, Encoding.row, encoding, Counter.read, hj, show ¬(j : Int) < 0 by omega]

theorem prepared_prefix : Agree (width w.length-1) (seed w) (ray one (phase w)) := by
  intro j hj
  by_cases lo : j < 0
  · rw [(root.after _).blank _ lo]
    simp [seed, Encoding.row, encoding, lo, Period.read]
  have eq := (inside w j.toNat (by omega)).trans (read_eq _ _)
  rwa [show (↑j.toNat : Int) = j by omega] at eq

theorem blank (j : Int) (hj : (width w.length : Int)-1 < j) : seed w j = false := by
  simp [seed, Encoding.row, encoding, show ¬ j < 0 by omega, show ¬ j.toNat < width w.length by omega,
    Period.read]

theorem stored (i : Nat) (hi : i < w.length) :
    seed w (tap i) = w[i] := by
  rw [inside w _ (tap_lt hi)]
  simpa [phase, List.getElem?_eq_getElem hi] using
    dial_spec w w.length (start w.length) (Nat.le_refl _) i hi

theorem cycle (n : Nat) (s : Nat) (hs : start n ≤ s) :
    Returns one (width n-1 : Int) s (2^n) := by
  cases n with
  | zero =>
    simp only [width, Int.ofNat_one, Int.sub_self]
    exact (root.initial _).later (by omega)
  | succ n =>
    rw [width, Int.natCast_succ, Int.add_sub_cancel, Nat.pow_succ, Nat.mul_two]
    exact (clock n).cycle.later hs

/-- All cells in the prepared prefix are restored together after 2^n
ticks. An arbitrary continuation to its right cannot disturb that copy. -/
theorem left_cycle {x : Row} (h : Agree (width w.length-1) x (seed w)) :
    Returns x (width w.length-1) 0 (2^w.length) := by
  have prepared : Agree (width w.length-1) x (ray one (phase w)) :=
    fun j hj => (h j hj).trans (prepared_prefix w j hj)
  have rep := cycle w.length (phase w) (Nat.le_add_right _ _)
  intro j hj
  rw [Nat.zero_add, prepared.after _ _ hj, ← add, rep _ hj, ← prepared _ hj]
  simp [ray, run]

theorem left (t : Nat) (ht : 2^w.length ∣ t) (j : Int) (hj : j < width w.length) :
    run (seed w) t (j-t) = seed w j := by
  obtain ⟨k, rfl⟩ := ht
  have h := (left_cycle w (fun _ _ => rfl)).times k j (by omega)
  simpa [ray, run] using h

theorem right (t : Nat) (ht : 2^(width w.length) ∣ t) (j : Int) (hj : 0 ≤ j) :
    run (seed w) t (j+t) = seed w j := by
  obtain ⟨k, rfl⟩ := ht
  let r := (width w.length : Int)-1
  have rep (m : Nat) : Cascade.frame (seed w) r (2^(width w.length)*m) (r-j) =
      Cascade.frame (seed w) r 0 (r-j) := by
    induction m with
    | zero => rw [Nat.mul_zero]
    | succ m ih =>
      rw [Nat.mul_succ, Cascade.prefix_period _ _ (blank w) (width w.length) _ _ (by unfold r; omega),
          ih]
  have eq := rep k
  unfold Cascade.frame at eq
  rw [show r + (↑(2^(width w.length)*k : Nat) : Int) - (r-j) =
      j + ↑(2^(width w.length)*k : Nat) by omega, run,
      show r + ↑(0:Nat) - (r-j) = j by omega] at eq
  exact eq

/-- At every multiple of the joint period, each whole block is a
literal copy. No condition is imposed on the intervening cells. -/
theorem copies (t : Nat) (ht : 2^(width w.length) ∣ t) (j : Nat) (hj : j < width w.length) :
    run (seed w) t (j-t : Int) = seed w j ∧ run (seed w) t (j+t : Int) = seed w j :=
  ⟨left w t (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt (room _))) ht) j (by omega),
   right w t ht j (by omega)⟩

theorem bits (t : Nat) (ht : 2^(width w.length) ∣ t) (i : Nat) (hi : i < w.length) :
    run (seed w) t (tap i-t : Int) = w[i] ∧ run (seed w) t (tap i+t : Int) = w[i] := by
  obtain ⟨a, b⟩ := copies w t ht _ (tap_lt hi)
  exact ⟨a.trans (stored w i hi), b.trans (stored w i hi)⟩

/-- The two copies have disjoint supports after the first positive
joint tick. In fact, the two observed windows are disjoint much sooner. -/
theorem separate (t : Nat) (pos : 0 < t) (ht : 2^(width w.length) ∣ t) :
    (width w.length : Int) - 1 - t < t := by
  have := Nat.le_of_dvd pos ht
  have : width w.length < 2^(width w.length) := Nat.lt_two_pow_self
  omega

/-- At a sufficiently late phase, the tap values uniquely specify the
whole prefix up through the last one. -/
theorem canonical (t : Nat) (ht : start w.length ≤ t)
    (hits : ∀ i, (hi : i < w.length) → ray one t (tap i) = w[i]) :
    Agree (width w.length-1) (ray one t) (seed w) := by
  let s := start w.length
  let p := 2^w.length
  let d := (t-s)%p
  let k := (t-s)/p
  have sum : s+d+p*k = t := by
    rw [Nat.add_assoc, Nat.mod_add_div]
    exact Nat.add_sub_of_le ht
  have same : Agree (width w.length-1) (ray one t) (ray one (s+d)) := by
    have rep := (cycle w.length (s+d) (Nat.le_add_right ..)).times k
    change Agree _ (ray one (s+d+p*k)) _ at rep
    rwa [sum] at rep
  have choose : d = dial s w w.length := by
    apply dial_unique w _ _ (Nat.le_refl _) _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    intro i hi
    have lt := tap_lt hi
    rw [read_eq, ← same _ (by omega), hits i hi, List.getElem?_eq_getElem hi]
    rfl
  rw [choose] at same
  intro j hj
  exact (same j hj).trans (prepared_prefix w j hj).symm

/-- Appending arbitrary bits never changes a previously prepared prefix. -/
theorem append (v : List Bool) : Agree (width w.length-1) (seed (w++v)) (seed w) := by
  have le : w.length ≤ (w++v).length := by simp
  have start_le : start w.length ≤ phase (w++v) :=
    Nat.le_trans (ready_mono (Nat.sub_le_sub_right le 1)) (Nat.le_add_right ..)
  have same := canonical w (phase (w++v)) start_le (by
    intro i hi
    rw [← read_eq, ← inside _ _ (tap_lt (Nat.lt_of_lt_of_le hi le)),
        stored _ _ (Nat.lt_of_lt_of_le hi le), List.getElem_append_left hi])
  have len : width w.length ≤ width (w++v).length := by
    cases hw : w.length with
    | zero => have := room (w++v).length; rw [width]; omega
    | succ n =>
      rw [width]
      have := tap_lt (show n < (w++v).length by omega)
      omega
  intro j hj
  exact (prepared_prefix _ j (by omega)).trans (same j hj)

/-- Observe just n physical sites on the left at time t. -/
def observe (t : Nat) :=
  List.ofFn fun i : Fin w.length => ray (seed w) t (tap i.val)

@[simp] theorem length (t : Nat) : (observe w t).length = w.length := by
  simp [observe]

theorem view (t i : Nat) (hi : i < w.length) :
    (observe w t)[i]'(by simpa) = ray one (phase w+t) (tap i) := by
  have lt := tap_lt hi
  simp only [observe, List.getElem_ofFn]
  rw [add, (prepared_prefix w).after t _ (by omega)]

/-- At any tick the left half-line is itself a valid encoding of
the newly observed word. This family is closed under arbitrary delays. -/
theorem closed (t : Nat) :
    Agree (width w.length-1) (ray (seed w) t) (seed (observe w t)) := by
  have h := canonical (observe w t) (phase w+t) (by rw [length]; unfold phase; omega)
    (by intro i hi; exact (view w t i (by simpa using hi)).symm)
  rw [length, add] at h
  intro j hj
  exact ((prepared_prefix w).after t j hj).trans (h j hj)

theorem compose (s t : Nat) : observe (observe w s) t = observe w (s+t) := by
  apply List.ext_getElem
  · simp
  intro i hi hi'
  have lt := tap_lt (show i < w.length by simpa using hi')
  simp only [observe, List.getElem_ofFn]
  rw [add, (closed w s).after _ _ (by omega)]
  rfl

theorem return_word (t : Nat) (ht : 2^w.length ∣ t) : observe w t = w := by
  apply List.ext_getElem
  · simp
  intro i _ hi
  have lt := tap_lt hi
  simp only [observe, List.getElem_ofFn, ray]
  rw [left w t ht _ (by omega), stored _ _ hi]

def untilCycle (n t : Nat) := 2^n - t % 2^n

theorem divides (n t : Nat) : 2^n ∣ t + untilCycle n t := by
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  have := Nat.mod_lt t pos
  refine ⟨t / 2^n + 1, ?_⟩
  rw [Nat.mul_succ]
  unfold untilCycle
  have := Nat.mod_add_div t (2^n)
  omega

/-- Restore the input at any time from just the n tap values, their
length and the elapsed time. No observation of the wake is required. -/
def decodeLeft (t : Nat) (v : List Bool) :=
  snapshot (phase v + untilCycle v.length t) v.length

theorem fast (t : Nat) : snapshot (phase w+t) w.length = observe w t := by
  apply List.ext_getElem
  · simp [snapshot]
  intro i hi _
  have lt : i < w.length := by simpa [snapshot] using hi
  simp only [snapshot, List.getElem_ofFn]
  rw [read_eq, view w t i lt]

theorem recoverLeft (t : Nat) : decodeLeft t (observe w t) = w := by
  rw [decodeLeft, fast, length, compose]
  exact return_word w _ (divides ..)

end Rule30.Fanout
