import Rule30.Simulation

/-!
Prescribe a finite trace at site 0 followed by an infinite stream of ones.
First propagate the boundary values forward on the positive half-line. At
the last time slice fix the nonpositive half-line to the stationary 10
pattern. Then reconstruct the missing past to the left, one row at a time.
-/

namespace Rule30.Stream

private def evenBit (i : Int) := decide (i % 2 = 0)

private theorem alternate (i : Int) : evenBit (i+1) = !evenBit i := by
  rw [Bool.eq_iff_iff]
  simp [evenBit]
  omega

private def Tail (x : Row) (n : Nat) : Prop :=
  ∀ i : Int, i ≤ -4 * (n : Int) → x i = evenBit i

-- At 0 the center bit is 1, so the right neighbor cannot disturb this tail.
private theorem stable {x : Row} (h : Tail x 0) : Tail (step x) 0 := by
  intro i hi
  by_cases he : i = 0
  · subst i
    rw [step, h _ (by decide), h _ (by decide)]
    rfl
  · rw [step, h _ (by omega), h _ hi, h _ (by omega), alternate,
        show evenBit (i-1) = !evenBit i by rw [Bool.eq_iff_iff]; simp [evenBit]; omega]
    cases evenBit i <;> rfl

-- Four consecutive alternating outputs force a particular preimage bit,
-- regardless of the two incoming bits on the right.
private theorem force (a b c d e f u : Bool)
    (h₀ : localRule c b a = u) (h₁ : localRule d c b = !u)
    (h₂ : localRule e d c = u) (h₃ : localRule f e d = !u) : f = u := by
  decide +revert

private theorem pull {x : Row} {n : Nat} (h : Tail (step x) n) : Tail x (n+1) := by
  intro i hi
  have a := h (i+4) (by omega)
  have b := h (i+3) (by omega)
  have c := h (i+2) (by omega)
  have d := h (i+1) (by omega)
  rw [show evenBit (i+4) = evenBit i by simp [evenBit]; omega] at a
  rw [show evenBit (i+3) = evenBit (i+1) by simp [evenBit]; omega, alternate] at b
  rw [show evenBit (i+2) = evenBit i by simp [evenBit]] at c
  rw [alternate] at d
  simp only [step, Int.add_assoc, Int.add_sub_assoc, Int.add_sub_cancel,
    show (4 : Int) - 1 = 3 by decide, show (3 : Int) - 1 = 2 by decide,
    show (2 : Int) - 1 = 1 by decide, show (1 : Int) - 1 = 0 by decide,
    Int.add_zero] at a b c d
  exact force _ _ _ _ _ _ _ a b c d

-- Boundary pair (x 0, x 1) and next row y determine each pair farther left.
private def back (y : Row) (b c : Bool) : Nat → Bool × Bool
  | 0 => (b, c)
  | n+1 =>
    let p := back y b c n
    (localRule (y (-(n : Int))) p.1 p.2, p.1)

private def stitch (x y : Row) : Row := fun i =>
  if i ≤ 0 then (back y (x 0) (x 1) (-i).toNat).1 else x i

private theorem stitch_right (x y : Row) (i : Int) (hi : 0 ≤ i) :
    stitch x y i = x i := by
  by_cases h : i = 0
  · subst i; rfl
  · simp [stitch, show ¬ i ≤ 0 by omega]

private theorem stitch_left (x y : Row) (n : Nat) :
    stitch x y (-(n : Int)) = (back y (x 0) (x 1) n).1 := by
  simp [stitch]

private theorem stitch_neighbor (x y : Row) (n : Nat) :
    stitch x y (-(n : Int) + 1) = (back y (x 0) (x 1) n).2 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show -((n+1 : Nat) : Int) + 1 = -(n : Int) by omega, stitch_left]
    rfl

private theorem undo (a b c : Bool) : localRule (localRule a b c) b c = a := by
  simp [localRule, Bool.xor_assoc]

private theorem step_stitch (x y : Row) (h : ∀ i, 0 < i → step x i = y i) :
    step (stitch x y) = y := by
  funext i
  by_cases hi : 0 < i
  · rw [step, stitch_right _ _ _ (by omega), stitch_right _ _ _ (by omega),
        stitch_right _ _ _ (by omega)]
    exact h i hi
  · let n := (-i).toNat
    rw [show i = -(n : Int) by omega, step,
        show -(n : Int) - 1 = -((n+1 : Nat) : Int) by omega,
        stitch_left, stitch_left, stitch_neighbor, back]
    exact undo _ _ _

-- Store a finite interval explicitly so repeated lookups share work.
private structure Slice where
  lo : Int
  cells : Array Bool
  fallback : Row

private def Slice.read (s : Slice) : Row := fun i =>
  if i < s.lo then s.fallback i else
  if h : (i-s.lo).toNat < s.cells.size then s.cells[(i-s.lo).toNat] else s.fallback i

private def tabulate (x : Row) (lo : Int) (len : Nat) : Slice :=
  ⟨lo, Array.ofFn (fun j : Fin len => x (lo + j.val)), x⟩

private theorem tabulate_eq (x : Row) (lo : Int) (len : Nat) :
    (tabulate x lo len).read = x := by
  funext i
  simp only [tabulate, Slice.read, Array.size_ofFn]
  split
  · rfl
  · split
    · rw [Array.getElem_ofFn]
      dsimp
      congr
      omega
    · rfl

private def put (x : Row) (b : Bool) : Row := fun i => if i = 0 then b else x i

private def compile (width : Nat) : List Bool → Row → Slice
  | [], x => tabulate (fun i => if i ≤ 0 then evenBit i else x i) 0 0
  | b :: bs, x =>
    let z := put x b
    let y := compile width bs (tabulate (step z) 1 bs.length).read
    tabulate (stitch z y.read) (-(width : Int)) (width+1)

private def synth (w : Nat) (bits : List Bool) (x : Row) := (compile w bits x).read

private theorem synth_cons (w : Nat) (b : Bool) (bs : List Bool) (x : Row) :
    synth w (b :: bs) x = stitch (put x b) (synth w bs (step (put x b))) := by
  simp only [synth, compile, tabulate_eq]

private theorem synth_right (w : Nat) (bits : List Bool) (x : Row) (i : Int) (hi : 0 < i) :
    synth w bits x i = x i := by
  cases bits with
  | nil => simp [synth, compile, tabulate_eq, show ¬ i ≤ 0 by omega]
  | cons b bs =>
    rw [synth_cons, stitch_right _ _ _ (by omega)]
    simp [put, show i ≠ 0 by omega]

private theorem synth_step (w : Nat) (b : Bool) (bs : List Bool) (x : Row) :
    step (synth w (b :: bs) x) = synth w bs (step (put x b)) := by
  rw [synth_cons]
  exact step_stitch _ _ (fun i hi => (synth_right _ _ _ i hi).symm)

private theorem synth_tail (w : Nat) (bits : List Bool) (x : Row) :
    Tail (synth w bits x) bits.length := by
  induction bits generalizing x with
  | nil =>
    intro i hi
    simp [synth, compile, tabulate_eq, show i ≤ 0 by simpa using hi]
  | cons b bs ih =>
    apply pull
    rw [synth_step]
    exact ih _

private theorem trace (w : Nat) (bits : List Bool) (x : Row) (t : Nat) :
    run (synth w bits x) t 0 = bits[t]?.getD true := by
  induction bits generalizing x t with
  | nil =>
    have h : Tail (run (synth w [] x) t) 0 := by
      induction t with
      | zero => exact synth_tail w [] x
      | succ t ih => exact stable ih
    simpa [evenBit] using h 0 (by decide)
  | cons b bs ih =>
    cases t with
    | zero => rw [run, synth_cons, stitch_right _ _ _ (by decide)]; rfl
    | succ t =>
      rw [List.getElem?_cons_succ, Nat.add_comm t 1, run_add,
          show run (synth w (b :: bs) x) 1 = step (synth w (b :: bs) x) by rfl,
          synth_step]
      exact ih _ _

private def checker : Period := ⟨[false,true], by decide⟩
private def blank : Period := ⟨[false], by decide⟩

private theorem read_checker (n : Nat) : checker.read n = decide (n%2 = 1) := by
  simp [Period.read, checker]
  have m : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases m with h | h <;> simp [h]

private theorem read_blank (n : Nat) : blank.read n = false := by
  simp [Period.read, blank]

/-- The finite patch occupies sites -4 * bits.length through 0 inclusive. -/
def encode : Encoding where
  left := checker
  right := blank
  start bits := -4 * (bits.length : Int)
  data bits :=
    let x := compile (4 * bits.length) bits (fun _ => false)
    List.ofFn fun j : Fin (4 * bits.length + 1) => x.read (-4 * (bits.length : Int) + j.val)

private theorem row_eq (bits : List Bool) :
    encode.row bits = synth (4 * bits.length) bits (fun _ => false) := by
  funext i
  simp only [Encoding.row, encode, read_blank, read_checker, List.length_ofFn]
  split
  · rw [synth_tail _ _ _ i (by omega)]
    simp [evenBit]
    omega
  · dsimp only
    split
    · rw [List.get_eq_getElem, List.getElem_ofFn]
      dsimp only
      congr 1
      omega
    · exact (synth_right _ _ (fun _ => false) i (by omega)).symm

/-- Every finite trace with a constant one continuation has a finite
description with the same two periodic tails. -/
theorem stream (bits : List Bool) :
    (∀ i : Int, 0 < i → encode.row bits i = false) ∧
    ∀ t : Nat, run (encode.row bits) t 0 = bits[t]?.getD true := by
  rw [row_eq]
  exact ⟨synth_right _ _ _, trace _ _ _⟩

end Rule30.Stream

namespace Rule30.Stream

/-- Prescribe the trace at zero while retaining an arbitrary right side. -/
def prescribe (bits : List Bool) (x : Row) : Row := synth (4*bits.length) bits x

theorem prescribe_right (bits : List Bool) (x : Row) (i : Int) (hi : 0<i) :
    prescribe bits x i=x i := synth_right _ _ _ _ hi

theorem prescribe_left (bits : List Bool) (x : Row) (i : Int)
    (hi : i≤ -4*(bits.length:Int)) :
    prescribe bits x i=decide (i%2=0) := synth_tail _ _ _ i hi

theorem prescribe_trace (bits : List Bool) (x : Row) (t : Nat) :
    run (prescribe bits x) t 0=bits[t]?.getD true := trace _ _ _ _

end Rule30.Stream
