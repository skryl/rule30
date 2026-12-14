import Rule30.Simulation
import Rule30.Cascade
import Rule30.Plan.Packed

/-!
A finite-state observer may inspect both outward moving half-lines
at once. On a finite patch between periodic tails, its entire input
and memory repeat within an explicit bound. The expanding interval
between the edges is outside the hypothesis.
-/
namespace Rule30.Edges

abbrev Half := Nat → Bool

/-- Read outwards from a-t and b+t respectively. The initial cutoffs
may overlap, and may be chosen separately for each input. -/
structure View where
  left : Half
  right : Half

def view (x : Row) (a b : Int) (t : Nat) : View :=
  ⟨fun j => run x t (a-t-j), fun j => run x t (b+t+j)⟩

def advance (v : View) : View :=
  ⟨fun j => localRule (v.left (j+2)) (v.left (j+1)) (v.left j),
   fun j => localRule (v.right j) (v.right (j+1)) (v.right (j+2))⟩

theorem step_view (x : Row) (a b : Int) (t : Nat) :
    view x a b (t+1) = advance (view x a b t) := by
  simp only [view, advance, run, step]
  congr 1 <;> funext j <;> congr 2 <;> omega

def Periodic (f : Half) (s p : Nat) := ∀ i ≥ s, f (i+p) = f i

theorem finite {f g : Half} {s p : Nat} (hp : 0 < p)
    (hf : Periodic f s p) (hg : Periodic g s p) (h : ∀ i < s+p, f i = g i) : f = g := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases lt : i < s+p
    · exact h i lt
    rw [show i = i-p+p by omega, hf _ (by omega), hg _ (by omega)]
    exact ih (i-p) (by omega)

variable (e : Encoding) (w : List Bool) (a b : Int)

def leftGap := (a - e.start w + 1).toNat
def rightGap := (e.start w + (e.data w).length - b).toNat

theorem periodic_left (t : Nat) :
    Periodic (view (e.row w) a b t).left (leftGap e w a) e.left.bits.length := by
  induction t with
  | zero =>
    intro j hj
    unfold leftGap at hj
    simp only [view, run, Int.ofNat_zero, Int.sub_zero]
    rw [Encoding.row, Encoding.row, if_pos (by omega), if_pos (by omega),
      show (e.start w - (a-↑(j+e.left.bits.length)) - 1).toNat =
        (e.start w - (a-j) - 1).toNat + e.left.bits.length by omega]
    simp [Period.read, Nat.add_mod_right]
  | succ t ih =>
    intro j hj
    rw [step_view]
    simp only [advance, show j+e.left.bits.length+2 = j+2+e.left.bits.length by omega,
      show j+e.left.bits.length+1 = j+1+e.left.bits.length by omega,
      ih j hj, ih (j+1) (by omega), ih (j+2) (by omega)]

theorem periodic_right (t : Nat) :
    Periodic (view (e.row w) a b t).right (rightGap e w b) e.right.bits.length := by
  induction t with
  | zero =>
    intro j hj
    unfold rightGap at hj
    simp only [view, run, Int.ofNat_zero, Int.add_zero]
    rw [Encoding.row, Encoding.row, if_neg (by omega), if_neg (by omega),
      dif_neg (by omega), dif_neg (by omega),
      show (b+↑(j+e.right.bits.length)-e.start w).toNat - (e.data w).length =
        (b+j-e.start w).toNat - (e.data w).length + e.right.bits.length by omega]
    simp [Period.read, Nat.add_mod_right]
  | succ t ih =>
    intro j hj
    rw [step_view]
    simp only [advance, show j+e.right.bits.length+2 = j+2+e.right.bits.length by omega,
      show j+e.right.bits.length+1 = j+1+e.right.bits.length by omega,
      ih j hj, ih (j+1) (by omega), ih (j+2) (by omega)]

def span := leftGap e w a + e.left.bits.length + (rightGap e w b + e.right.bits.length)

def code (t : Nat) : Nat :=
  let v := view (e.row w) a b t
  let n := leftGap e w a + e.left.bits.length
  Plan.Packed.pack (fun i => if i < n then v.left i else v.right (i-n)) (span e w a b)

theorem complete {s t : Nat} (h : code e w a b s = code e w a b t) :
    view (e.row w) a b s = view (e.row w) a b t := by
  let n := leftGap e w a + e.left.bits.length
  have left : (view (e.row w) a b s).left = (view (e.row w) a b t).left := by
    apply finite e.left.positive (periodic_left e w a b s) (periodic_left e w a b t)
    intro i hi
    simpa [code, Plan.Packed.pack_bit, hi, show i < span e w a b by unfold span; omega]
      using congrArg (fun r => Nat.testBit r i) h
  have right : (view (e.row w) a b s).right = (view (e.row w) a b t).right := by
    apply finite e.right.positive (periodic_right e w a b s) (periodic_right e w a b t)
    intro i hi
    have lt : n+i < span e w a b := by unfold n span; omega
    have hit := congrArg (fun r => Nat.testBit r (n+i)) h
    have ge : ¬n+i < n := by omega
    unfold n at hit lt ge
    simpa [code, Plan.Packed.pack_bit, lt, ge, Nat.add_sub_cancel_left] using hit
  have ext {u v : View} (l : u.left = v.left) (r : u.right = v.right) : u = v := by
    cases u; cases v; congr
  exact ext left right

theorem code_lt (t : Nat) : code e w a b t < 2^span e w a b := Plan.Packed.pack_lt ..

/-- The observer has finitely many states. Its update may depend on both
outward half-lines, with no bound on how deep into a tail it can see. -/
structure Observer (m : Nat) where
  initial : Fin m
  next : Fin m → View → Fin m

variable {m : Nat} (o : Observer m)

def memory : Nat → Fin m
  | 0 => o.initial
  | t+1 => o.next (memory t) (view (e.row w) a b t)

def state (t : Nat) := (memory e w a b o t, view (e.row w) a b t)

theorem next_state (t : Nat) : state e w a b o (t+1) =
    (o.next (state e w a b o t).1 (state e w a b o t).2,
      advance (state e w a b o t).2) := by
  simp only [state, memory, step_view]

/-- At most one period and one nonperiodic prefix of each half-line need
to be stored per tick. Carrying m more states multiplies the bound by m. -/
theorem repeats :
    ∃ i j, i < j ∧ j ≤ 2^span e w a b * m ∧
      ∀ k, state e w a b o (i+k) = state e w a b o (j+k) := by
  let n := 2^span e w a b
  let f t := code e w a b t + n * (memory e w a b o t).val
  have bounded (t : Nat) : f t < n * m := by
    have h := Nat.mul_le_mul_left n (memory e w a b o t).isLt
    rw [Nat.mul_succ] at h
    have c : code e w a b t < n := code_lt ..
    unfold f
    omega
  obtain ⟨i,j,lt,le,eq⟩ := Cascade.duplicate _ f bounded
  refine ⟨i,j,lt,le,?_⟩
  have c := congrArg (· % n) eq
  have d := congrArg (· / n) eq
  have pos : 0 < n := Nat.pow_pos (by decide)
  have ci : code e w a b i < n := code_lt ..
  have cj : code e w a b j < n := code_lt ..
  simp only [f, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ci, Nat.mod_eq_of_lt cj] at c
  simp only [f, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt ci, Nat.div_eq_of_lt cj,
    Nat.zero_add] at d
  intro k
  induction k with
  | zero => exact Prod.ext (Fin.ext d) (complete e w a b c)
  | succ k ih =>
    simp only [Nat.add_succ, next_state, ih]

/-- Time must be read through the observer's memory. In particular a finite
clock is permitted, whereas a free unbounded external tick counter is not.
If the alarm is computable on these views, the right side is a finite test. -/
theorem hit_iff (alarm : Fin m × View → Prop) :
    (∃ t, alarm (state e w a b o t)) ↔
    ∃ t < 2^span e w a b * m, alarm (state e w a b o t) := by
  obtain ⟨i,j,lt,le,rep⟩ := repeats e w a b o
  constructor
  · rintro ⟨t, hit⟩
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases before : t < j
      · exact ⟨t,by omega,hit⟩
      apply ih (i+(t-j)) (by omega)
      rw [rep, show j+(t-j) = t by omega]
      exact hit
  · rintro ⟨t, _, hit⟩
    exact ⟨t, hit⟩

end Rule30.Edges
