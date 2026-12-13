import Rule30.Plan.Pass
import Rule30.Plan.Pinned
import Rule30.Plan.Planes
import Rule30.Locality

/-!
A detector must stay silent at every tick of every unmarked source
orbit. This condition does not mention checkpoints or tape decoders.
-/
namespace Rule30.Plan.Quiet
open CTS Planes

def Hits (w : List Bool) := Halts next pilot.marked (initial pilot.prog w)

/-- The eight pilot inputs used by the finite search. -/
def Sample (w : List Bool) :=
  (∃ n, 1 ≤ n ∧ n ≤ 6 ∧ w = List.replicate n false) ∨
  w = [true] ∨ w = [false, true, false]

private theorem no_ones (q : pilot.Phase) (n t : Nat) :
    ¬ pilot.marked (iterateSource next ⟨q, List.replicate n false⟩ t) := by
  induction t generalizing q n with
  | zero =>
    cases n <;> simp [iterateSource, Target.marked, List.replicate_succ]
  | succ t ih =>
    cases n with
    | zero => exact ih q 0
    | succ n =>
      rw [List.replicate_succ]
      exact ih (pilot.inc q) n

theorem zeros (n : Nat) : ¬ Hits (List.replicate n false) := by
  rintro ⟨t, hit⟩
  exact no_ones ⟨0, by decide⟩ n t hit

/-- The orbit from 1 closes after six individual tag steps. -/
private theorem cycle (t : Nat) :
    ¬ pilot.marked (iterateSource next (initial pilot.prog [true]) t) := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 => unfold Target.marked; decide
  | t+6 => exact cycle t

private theorem skip {q : pilot.Phase} {w : List Bool}
    (fired : Halts next pilot.marked ⟨q, false::w⟩) :
    Halts next pilot.marked ⟨pilot.inc q, w⟩ := by
  obtain ⟨t, ht⟩ := fired
  cases t with
  | zero => simp [Target.marked, iterateSource] at ht
  | succ t => exact ⟨t, ht⟩

/-- Three more zeros delay the return to the same six-state cycle. -/
theorem leading_one (n : Nat) : ¬ Hits (true :: List.replicate (3*n) false) := by
  let q : pilot.Phase := ⟨1, by decide⟩
  have after : ¬ Halts next pilot.marked
      ⟨q, List.replicate (3*n) false ++ [true,false]⟩ := by
    induction n with
    | zero =>
      rintro ⟨t, h⟩
      exact cycle (t+1) h
    | succ n ih =>
      rw [show 3*(n+1) = 3*n+1+1+1 by omega]
      simp only [List.replicate_succ, List.cons_append]
      intro hit
      have eq : pilot.inc (pilot.inc (pilot.inc q)) = q := by decide
      have ret := skip (skip (skip hit))
      rw [eq] at ret
      exact ih ret
  rintro ⟨t, ht⟩
  cases t with
  | zero =>
    have neq : (⟨0, by decide⟩ : pilot.Phase) ≠ pilot.mark := by decide
    exact neq ht.1
  | succ t => exact after ⟨t, ht⟩

theorem silent {w : List Bool} (hw : Sample w) : ¬ Hits w := by
  rcases hw with ⟨n, _, _, rfl⟩ | rfl | rfl
  · exact zeros n
  · rintro ⟨t, h⟩
    exact cycle t h
  · rintro ⟨t, h⟩
    cases t with
    | zero =>
      have h0 : ¬ pilot.marked (initial pilot.prog [false, true, false]) := by
        unfold Target.marked; decide
      exact h0 h
    | succ t => exact cycle (t+1) h

private theorem reset (w : List Bool) :
    next (next (next (initial pilot.prog (false::false::false::w)))) = initial pilot.prog w := by
  simp [next, initial, pilot]

/-- Reading the final 1 after 3k+2 zeros immediately reaches the mark. -/
theorem late (k : Nat) : Hits (List.replicate (3*k+2) false ++ [true]) := by
  refine ⟨3*k+2, ?_⟩
  induction k with
  | zero => unfold Target.marked; decide
  | succ k ih =>
    rw [show 3*(k+1)+2 = 3*k+2+1+1+1 by omega]
    simp only [List.replicate_succ, List.cons_append] at ih ⊢
    rw [iterateSource, iterateSource, iterateSource, reset]
    exact ih

/-- Equality of a sampled window at some earlier time is enough for a
false positive. The bound and window are parameters of the search. -/
def Covers (enc : List Bool → Row) (i : Int) (width horizon : Nat) :=
  ∀ y : Row, ∃ w, Sample w ∧ ∃ t ≤ horizon, slice (run (enc w) t) i width = slice y i width

def Detects (enc : List Bool → Row) (i : Int) (width : Nat) (alarm : List Bool → Prop) :=
  ∀ w, Hits w ↔ ∃ t, alarm (slice (run (enc w) t) i width)

/-- No fixed predicate of the window can signal exactly the marked inputs
when silent orbits have already visited every pattern. -/
theorem no_alarm {enc : List Bool → Row} {i : Int} {width horizon : Nat}
    (h : Covers enc i width horizon) (alarm : List Bool → Prop) : ¬ Detects enc i width alarm := by
  intro correct
  obtain ⟨s, fire⟩ := (correct _).mp (late 0)
  obtain ⟨w, hw, t, _, eq⟩ := h (run (enc (List.replicate 2 false ++ [true])) s)
  exact silent hw ((correct _).mpr ⟨t, by rw [eq]; exact fire⟩)

/-- After n leading zeros at least n initial sites agree, regardless of
the final bit. Allow arbitrary header, data and suffix subject to this. -/
def Common (e : Encoding) :=
  ∀ n : Nat, ∃ p u v : List Bool, n ≤ p.length ∧
    e.data (List.replicate n false ++ [true]) = p ++ u ∧
    e.data (List.replicate n false ++ [false]) = p ++ v

theorem common_prefix (e : Encoding) (header : List Bool)
    (block : Bool → List Bool) (nonempty : 0 < (block false).length)
    (code : ∀ w, w ≠ [] → ∃ trailer, e.data w = header ++ w.flatMap block ++ trailer) :
    Common e := by
  intro n
  have long : n ≤ ((List.replicate n false).flatMap block).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [List.replicate_succ, List.flatMap_cons, List.length_append]
      omega
  obtain ⟨s, yes⟩ := code (List.replicate n false ++ [true]) (by simp)
  obtain ⟨t, no⟩ := code (List.replicate n false ++ [false]) (by simp)
  refine ⟨header ++ (List.replicate n false).flatMap block, block true ++ s,
    block false ++ t, by rw [List.length_append]; omega, ?_, ?_⟩ <;>
    simp [yes, no, List.flatMap_append]

theorem common_block (e : Encoding) (header trailer : List Bool)
    (block : Bool → List Bool) (nonempty : 0 < (block false).length)
    (code : ∀ w, e.data w = header ++ w.flatMap block ++ trailer) : Common e :=
  common_prefix e header block nonempty (fun w _ => ⟨trailer, code w⟩)

private theorem common_site {e : Encoding} {a : Int} (start : ∀ w, e.start w = a)
    {u v p s t : List Bool} (x : e.data u = p ++ s) (y : e.data v = p ++ t)
    (j : Int) (hj : j < a+p.length) : e.row u j = e.row v j := by
  by_cases h : j < a
  · simp [Encoding.row, start, h]
  have hp : (j-a).toNat < p.length := by omega
  have hs : (j-a).toNat < (p++s).length := by simp; omega
  have ht : (j-a).toNat < (p++t).length := by simp; omega
  simp only [List.length_append] at hs ht
  simp [Encoding.row, start, h, x, y, hs, ht, List.getElem_append_left hp]

/-- For every fixed observation window, two inputs with opposite outcomes
produce identical traces forever. This even rules out using the history
of the window. There is no restriction on the right period. -/
theorem indistinguishable {e : Encoding} {a : Int} (start : ∀ w, e.start w = a)
    (alt : e.left.bits = [false,true] ∨ e.left.bits = [true,false]) (common : Common e)
    (i : Int) (width : Nat) :
    ∃ u v, Hits u ∧ ¬ Hits v ∧
      (fun t => slice (run (e.row u) t) i width) =
      (fun t => slice (run (e.row v) t) i width) := by
  let r : Int := i + width - 1
  let n := (r-a+2).toNat
  let k := (r+9*n-a).toNat
  let m := 3*k+2
  let u := List.replicate m false ++ [true]
  let v := List.replicate m false ++ [false]
  have quiet : ¬ Hits v := by
    unfold v
    rw [← List.replicate_succ']
    exact zeros _
  refine ⟨u, v, late k, quiet, ?_⟩
  obtain ⟨p, s, z, len, x, y⟩ := common m
  have bound (w : List Bool) : r ≤ e.start w - 2 + 2*n := by
    rw [start]; unfold n; omega
  funext t
  apply List.ext_getElem
  · simp
  intro j hj hj'
  rw [get_slice, get_slice]
  simp only [length_slice] at hj
  have inside : i+j ≤ r := by unfold r; omega
  rw [Pinned.alternating_freeze e u r alt n (bound u) t _ inside,
    Pinned.alternating_freeze e v r alt n (bound v) t _ inside]
  apply light_cone
  intro q _ hq
  have ht := Nat.min_le_right t (9*n)
  exact common_site start x y q (by unfold m k at len; omega)

theorem no_alternating {e : Encoding} {a : Int} (start : ∀ w, e.start w = a)
    (alt : e.left.bits = [false,true] ∨ e.left.bits = [true,false]) (common : Common e)
    (i : Int) (width : Nat) (alarm : List Bool → Prop) : ¬ Detects e.row i width alarm := by
  intro correct
  obtain ⟨u, v, yes, no, eq⟩ := indistinguishable start alt common i width
  obtain ⟨t, fire⟩ := (correct u).mp yes
  exact no ((correct v).mpr ⟨t, (congrFun eq t) ▸ fire⟩)

end Rule30.Plan.Quiet
