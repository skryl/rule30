import Rule30.Stream

/-! A stationary one excludes a family of left backgrounds from the plan. -/
namespace Rule30.Plan.Pinned

/-- Hold the left neighbor at one and discard the right edge of the cone. -/
private def shrinkAux (a : Bool) : List Bool → List Bool
  | b :: c :: xs => localRule a b c :: shrinkAux b (c :: xs)
  | _ => []

private def many (x : List Bool) : Nat → List Bool
  | 0 => x
  | t+1 => many (shrinkAux true x) t

private def chunk (x : Row) (i : Int) : Nat → List Bool
  | 0 => []
  | n+1 => x (i+1) :: chunk x (i+1) n

private theorem shrink (x : Row) (i : Int) (n : Nat) :
    shrinkAux (x i) (chunk x i (n+1)) = chunk (step x) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [chunk, chunk, shrinkAux, chunk, ← ih]
    simp only [chunk, step, Int.add_sub_cancel, localRule]

def Held (x : Row) (i : Int) := ∀ t, run x t i = true

theorem Held.after {x : Row} {i : Int} (h : Held x i) (t : Nat) : Held (run x t) i :=
  fun s => by rw [← run_add]; exact h _

private theorem cone {x : Row} {i : Int} (h : Held x i) (t n : Nat) :
    chunk (run x t) i n = many (chunk x i (n+t)) t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [show t+1 = 1+t by omega, run_add, ih (h.after 1),
      show n+(1+t) = n+t+1 by omega, show 1+t = t+1 by omega, many]
    have hh : x i = true := h 0
    rw [← hh, shrink]
    rfl

private theorem stable {x : Row} {i : Int} (h : Held x i)
    (pair : chunk x i 2 = [false, true]) (t : Nat) :
    chunk (run x t) i 2 = [false, true] := by
  induction t with
  | zero => exact pair
  | succ t ih =>
    rw [run, ← shrink, h t]
    simp only [chunk, List.cons.injEq] at ih
    simp [chunk, ih, shrinkAux, localRule]

-- The following cases avoid a full table of 2048 right neighborhoods.
private theorem four (a b c d : Bool) :
    many [false,false,false,true,a,b,c,d] 4 = [false,false,false,false] := by
  decide +revert

private theorem two (a b : Bool) :
    many [false,false,true,a,b] 2 = [false,false,false] := by
  decide +revert

private theorem threeZero {x : Row} {i : Int} (h : Held x i)
    (z : chunk x i 3 = [false,false,false]) :
    chunk (run x 6) i 2 = [false,true] := by
  have h4 (a : Bool) (ha : x (i+1+1+1+1) = a) :
      chunk x i 4 = [false,false,false,a] := by
    simp only [chunk, List.cons.injEq] at z
    simp [chunk, z, ha]
  cases ha : x (i+1+1+1+1) with
  | false =>
    rw [show 6 = 2+4 by decide, run_add]
    apply stable (h.after 2)
    rw [cone h, h4 false ha]
    rfl
  | true =>
    have eq : chunk (run x 4) i 4 = [false,false,false,false] := by
      rw [cone h]
      simp only [chunk, List.cons.injEq] at z
      simp only [chunk, z.1, z.2.1, z.2.2.1, ha]
      exact four _ _ _ _
    rw [show 6 = 4+2 by decide, run_add, cone (h.after 4), eq]
    rfl

private theorem twoZero {x : Row} {i : Int} (h : Held x i)
    (z : chunk x i 2 = [false,false]) :
    chunk (run x 8) i 2 = [false,true] := by
  simp only [chunk, List.cons.injEq] at z
  cases ha : x (i+1+1+1) with
  | false =>
    rw [show 8 = 6+2 by decide, run_add]
    apply stable (h.after 6)
    apply threeZero h
    simp [chunk, z, ha]
  | true =>
    rw [show 8 = 2+6 by decide, run_add]
    apply threeZero (h.after 2)
    rw [cone h]
    simp only [chunk, z.1, z.2.1, ha]
    exact two _ _

/-- The two cells just to the right of a permanently high site settle by tick 9. -/
theorem nine {x : Row} {i : Int} (h : Held x i) :
    run x 9 (i+1) = false ∧ run x 9 (i+2) = true := by
  have pair : chunk (run x 9) i 2 = [false,true] := by
    cases e : x (i+1) with
    | false =>
      cases f : x (i+1+1) with
      | false =>
        rw [show 9 = 8+1 by decide, run_add]
        apply stable (h.after 8)
        apply twoZero h
        simp [chunk, e, f]
      | true => apply stable h; simp [chunk, e, f]
    | true =>
      have lo : run x 1 (i+1) = false := by
        simp [step, run, show x i = true from h 0, e, localRule]
      rw [show 9 = 1+8 by decide, run_add]
      cases f : run x 1 (i+1+1) with
      | false => apply twoZero (h.after 1); simp [chunk, lo, f]
      | true => apply stable (h.after 1); simp [chunk, lo, f]
  simpa [chunk, Int.add_assoc] using pair

private theorem back {x : Row} {i : Int} (h : Held x i) :
    (∀ t, run x t (i-1) = false) ∧ Held x (i-2) := by
  have low (t : Nat) : run x t (i-1) = false := by
    have g := h (t+1)
    simpa [run, step, localRule, h t] using g
  refine ⟨low, ?_⟩
  intro t
  have g := low (t+1)
  simpa [run, step, localRule, h t, show i-1-1 = i-2 by omega] using g

private theorem left {x : Row} {i : Int} (h : Held x i) (j : Int) (hj : j ≤ i) (t : Nat) :
    run x t j = x j := by
  have aux (n : Nat) (k : Int) (hk : Held x k) (lo : j ≤ k) (hi : k ≤ j+2*n) :
      run x t j = x j := by
    induction n generalizing k with
    | zero =>
      rw [show j = k by omega]
      exact (hk t).trans (hk 0).symm
    | succ n ih =>
      by_cases eq : j = k
      · rw [eq]; exact (hk t).trans (hk 0).symm
      obtain ⟨low, prev⟩ := back hk
      by_cases near : j = k-1
      · rw [near]; exact (low t).trans (low 0).symm
      exact ih (k-2) prev (by omega) (by omega)
  exact aux (i-j).toNat i h hj (by omega)

theorem spread {x : Row} {i : Int} (h : Held x i) (n : Nat) :
    Held (run x (9*n)) (i+2*n) := by
  induction n with
  | zero => simpa [run] using h
  | succ n ih =>
    rw [Nat.mul_succ, run_add, show i + 2*↑(n+1) = i+2*n+2 by omega]
    intro t
    rw [← run_add, Nat.add_comm, run_add]
    exact (nine (ih.after t)).2

/-- A finite search horizon for an arbitrary fixed detector, including one
that straddles the held site. The upper bound is inclusive. -/
theorem bounded (d : Detector) (x : Row) (i : Int) (T n : Nat)
    (h : Held (run x T) i) (covers : d.start + d.pattern.length ≤ i + 2*n + 1) :
    d.eventually x ↔ ∃ t, t ≤ T + 9*n ∧ d.fires (run x t) := by
  constructor
  · rintro ⟨t, fired⟩
    by_cases ht : t ≤ T + 9*n
    · exact ⟨t, ht, fired⟩
    refine ⟨T+9*n, Nat.le_refl _, ?_⟩
    have pin : Held (run x (T+9*n)) (i+2*n) := by
      rw [run_add]
      exact spread h n
    intro j
    have e := left pin (d.start + j.val) (by omega) (t-(T+9*n))
    rw [← run_add, Nat.add_sub_of_le (by omega)] at e
    exact e.symm.trans (fired j)
  · rintro ⟨t, _, fired⟩
    exact ⟨t, fired⟩

def Alternating (x : Row) (i : Int) :=
  x i = true ∧ ∀ j ≤ i, x (j-1) = !x j

theorem pin_of_alternating {x : Row} {i : Int} (h : Alternating x i) : Held x i := by
  have keep (y : Row) (hy : Alternating y i) (j : Int) (le : j ≤ i) :
      step y j = y j := by
    unfold step localRule
    rw [hy.2 j le]
    by_cases he : j = i
    · simp [he, hy.1]
    have e := hy.2 (j+1) (by omega)
    rw [Int.add_sub_cancel] at e
    rw [e]
    cases y (j+1) <;> rfl
  have inv (t : Nat) : Alternating (run x t) i := by
    induction t with
    | zero => exact h
    | succ t ih =>
      rw [run]
      refine ⟨(keep _ ih i (by omega)).trans ih.1, ?_⟩
      intro j le
      rw [keep _ ih _ (by omega), keep _ ih _ le, ih.2 _ le]
  exact fun t => (inv t).1

private theorem leftBits (e : Encoding) (w : List Bool)
    (h : e.left.bits = [false,true] ∨ e.left.bits = [true,false]) :
    ∃ i, e.start w - 2 ≤ i ∧ Alternating (e.row w) i := by
  have alt (j : Int) (hj : j < e.start w) : e.row w (j-1) = !e.row w j := by
    rw [Encoding.row, Encoding.row, if_pos (show j-1 < e.start w by omega), if_pos hj]
    let n := (e.start w - j - 1).toNat
    rw [show (e.start w - (j-1) - 1).toNat = n + 1 by omega]
    change e.left.read (n+1) = !e.left.read n
    have split : ((n+1)%2 = 1 ∧ n%2 = 0) ∨ ((n+1)%2 = 0 ∧ n%2 = 1) := by omega
    rcases h with h | h <;> rcases split with s | s <;>
      simp [Period.read, h, s.1, s.2]
  rcases h with h | h
  · refine ⟨e.start w - 2, by omega, ?_, fun j hj => alt j (by omega)⟩
    rw [Encoding.row, if_pos (by omega), show (e.start w - (e.start w - 2) - 1).toNat = 1 by omega]
    simp [Period.read, h]
  · refine ⟨e.start w - 1, by omega, ?_, fun j hj => alt j (by omega)⟩
    rw [Encoding.row, if_pos (by omega), show (e.start w - (e.start w - 1) - 1).toNat = 0 by omega]
    simp [Period.read, h]

/-- This bound depends only on the detector and the start of the finite patch.
There is no restriction on the patch or on the right period. -/
theorem alternating_bound (e : Encoding) (d : Detector) (w : List Bool)
    (h : e.left.bits = [false,true] ∨ e.left.bits = [true,false]) :
    d.eventually (e.row w) ↔
    ∃ t, t ≤ 9 * ((d.start + d.pattern.length - e.start w + 2).toNat / 2) ∧
      d.fires (run (e.row w) t) := by
  obtain ⟨i, hi, alt⟩ := leftBits e w h
  let n := (d.start + d.pattern.length - e.start w + 2).toNat / 2
  have cov : d.start + d.pattern.length ≤ i + 2*n + 1 := by unfold n; omega
  simpa [n] using bounded d (e.row w) i 0 n (pin_of_alternating alt) cov

/-- Once the alternating region reaches r, all sites up to r are frozen.
This statement is simultaneous over the whole left half-line. -/
theorem alternating_freeze (e : Encoding) (w : List Bool) (r : Int)
    (h : e.left.bits = [false,true] ∨ e.left.bits = [true,false]) (n : Nat)
    (covers : r ≤ e.start w - 2 + 2*n) (t : Nat) (j : Int) (hj : j ≤ r) :
    run (e.row w) t j = run (e.row w) (min t (9*n)) j := by
  by_cases early : t ≤ 9*n
  · rw [Nat.min_eq_left early]
  rw [Nat.min_eq_right (by omega)]
  obtain ⟨i, hi, alt⟩ := leftBits e w h
  have same := left (spread (pin_of_alternating alt) n) j (by omega) (t-9*n)
  rwa [← run_add, Nat.add_sub_of_le (by omega)] at same

/-- The current Stream compiler has a computable observation bound. -/
theorem stream_bound (d : Detector) (bits : List Bool) (n : Nat)
    (covers : d.start + d.pattern.length ≤ 2*n + 1) :
    d.eventually (Stream.encode.row bits) ↔
    ∃ t, t ≤ bits.length + 9*n ∧ d.fires (run (Stream.encode.row bits) t) := by
  apply bounded d _ 0 bits.length n _ (by omega)
  intro t
  rw [← run_add, (Stream.stream bits).2]
  rw [List.getElem?_eq_none (by omega)]
  rfl

-- The first nine right neighbors are 101000100. The left checkerboard
-- anchors site zero, without imposing an external boundary at any tick.
private def witness (i : Int) :=
  if i ≤ 0 then decide (i % 2 = 0) else decide (i = 1 ∨ i = 3 ∨ i = 7)

theorem eight_not_enough : ∃ x, Held x 0 ∧ run x 8 1 = true := by
  have inv : Alternating witness 0 := by
    refine ⟨by decide, ?_⟩
    intro j hj
    rw [Bool.eq_iff_iff]
    simp [witness, hj, show j-1 ≤ 0 by omega]
    omega
  have pin := pin_of_alternating inv
  have c : chunk (run witness 8) 0 1 = [true] := by
    rw [cone pin]
    decide
  exact ⟨witness, pin, by simpa [chunk] using c⟩

end Rule30.Plan.Pinned
