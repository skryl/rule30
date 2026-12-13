import Rule30.Basic

namespace Rule30

/-- The rows disagree at `j` and agree everywhere strictly to its right. -/
def Rightmost (x y : Row) (j : Int) : Prop :=
  x j ≠ y j ∧ ∀ i > j, x i = y i

theorem Rightmost.unique {x y : Row} {j k : Int}
    (hj : Rightmost x y j) (hk : Rightmost x y k) : j = k := by
  have hjk : ¬ j < k := fun h => hk.1 (hj.2 k h)
  have hkj : ¬ k < j := fun h => hj.1 (hk.2 j h)
  omega

/-- A nonempty set of differences bounded above has a rightmost element. -/
theorem exists_rightmost {x y : Row} {r : Int}
    (hne : x ≠ y) (hr : ∀ i > r, x i = y i) : ∃ j, Rightmost x y j := by
  simp only [ne_eq, funext_iff, Classical.not_forall] at hne
  obtain ⟨i, hi⟩ := hne
  -- Search down from the upper bound to a known point of disagreement.
  have search (n : Nat) (b : Int) (hb : ∀ j > b, x j = y j) (hd : b ≤ i + n) :
      ∃ j, Rightmost x y j := by
    induction n generalizing b with
    | zero => exact ⟨i, hi, fun j hj => hb j (by omega)⟩
    | succ n ih =>
      by_cases h : x b = y b
      · refine ih (b - 1) ?_ (by omega)
        intro j hj
        by_cases heq : j = b
        · exact heq.symm ▸ h
        · exact hb j (by omega)
      · exact ⟨b, h, hb⟩
  exact search (r - i).toNat r hr (by omega)

/-- With center and right inputs fixed, XOR preserves a left-input difference. -/
theorem Rightmost.next {x y : Row} {j : Int} (h : Rightmost x y j) :
    Rightmost (step x) (step y) (j + 1) := by
  constructor
  · simp only [step, localRule, Int.add_sub_cancel, h.2 (j+1) (by omega),
      h.2 (j+1+1) (by omega), ne_eq, Bool.xor_left_inj]
    exact h.1
  · intro i hi
    simp only [step, h.2 (i-1) (by omega), h.2 i (by omega), h.2 (i+1) (by omega)]

theorem Rightmost.after {x y : Row} {j : Int} (h : Rightmost x y j) (t : Nat) :
    Rightmost (run x t) (run y t) (j + t) := by
  induction t with
  | zero => simpa [run] using h
  | succ t ih => simpa only [run, Int.natCast_succ, ← Int.add_assoc] using ih.next

theorem run_ne_of_bounded {x y : Row} {r : Int}
    (hne : x ≠ y) (hr : ∀ i > r, x i = y i) (t : Nat) : run x t ≠ run y t := by
  obtain ⟨j, hj⟩ := exists_rightmost hne hr
  exact fun heq => (hj.after t).1 (congrFun heq (j + t))

/-- If a perturbation and its background both recur under the same spacetime
shift, the shift must be one cell to the right per tick. Only a right bound
on the differences is needed. -/
theorem localized_glider_speed {x bg : Row} {r d : Int} {p : Nat}
    (hne : x ≠ bg) (hr : ∀ i > r, x i = bg i)
    (hx : ∀ i, run x p i = x (i - d)) (hbg : ∀ i, run bg p i = bg (i - d)) :
    d = (p : Int) := by
  obtain ⟨j, hj⟩ := exists_rightmost hne hr
  have shifted : Rightmost (run x p) (run bg p) (j + d) := by
    constructor
    · rw [hx, hbg, Int.add_sub_cancel]
      exact hj.1
    · intro i hi
      rw [hx, hbg]
      exact hj.2 (i - d) (by omega)
  have := shifted.unique (hj.after p)
  omega

/-- Concatenate fixed-width binary words on the full integer line. -/
def blockEncode {α : Type} {w : Nat} (hw : 0 < w)
    (code : α → Fin w → Bool) (x : Int → α) : Row := fun i =>
  code (x (i / (w : Int))) ⟨(i % (w : Int)).toNat, by
    have := Int.emod_lt_of_pos i (show (0 : Int) < w by omega)
    omega⟩

/-- No fixed-width encoding with two distinct words can make every source
row evolve to one common row. This excludes exact injective block simulation
of an erasing automaton, even with a fixed shift of the common output. -/
theorem block_no_erasure {α : Type} {w : Nat} (hw : 0 < w)
    {code : α → Fin w → Bool} {a b : α} (hd : code a ≠ code b)
    (t : Nat) (target : Row) :
    ¬ ∀ x : Int → α, run (blockEncode hw code x) t = target := by
  let x : Int → α := fun _ => a
  let y : Int → α := fun i => if i = 0 then b else a
  have hne : blockEncode hw code x ≠ blockEncode hw code y := by
    intro heq
    apply hd
    funext k
    have hk := congrFun heq (k.val : Int)
    have hlt : (k.val : Int) < w := by omega
    simp [blockEncode, x, y, Int.ediv_eq_zero_of_lt (by omega) hlt,
      Int.emod_eq_of_lt (by omega) hlt] at hk
    exact hk
  have hr : ∀ i > (w : Int), blockEncode hw code x i = blockEncode hw code y i := by
    intro i hi
    have hpos : (1 : Int) ≤ i / w :=
      (Int.le_ediv_iff_mul_le (by omega)).2 (by omega)
    simp [blockEncode, x, y, show i / (w : Int) ≠ 0 by omega]
  intro erase
  exact run_ne_of_bounded hne hr t ((erase x).trans (erase y).symm)

end Rule30
