import Rule30.Plan.Quiet
import Rule30.Plan.PackedSound
import Rule30.Plan.PackedCheck

/-!
A clock-independent exclusion for a pilot encoder with a five-cell
header and ordinary binary blocks. The trailer may depend on the input.
The right background can have any period.
-/
namespace Rule30.Plan.Header
open Packed Planes

structure Layout (e : Encoding) where
  header : List Bool
  head : header.length = 5
  width : Nat
  small : 1 ≤ width
  large : width ≤ 6
  block : Bool → List Bool
  size : ∀ a, (block a).length = width
  distinct : block false ≠ block true
  start : ∀ w, e.start w = 0
  data : ∀ w, w ≠ [] → ∃ s, e.data w = header ++ w.flatMap block ++ s

/-- Both inputs have at least 512 zeros after the first block. -/
def word (a : Bool) := a :: List.replicate 513 false

theorem silent (a : Bool) : ¬ Quiet.Hits (word a) := by
  cases a with
  | false =>
    unfold word
    rw [← List.replicate_succ]
    exact Quiet.zeros _
  | true => exact Quiet.leading_one 171

def number (w : List Bool) := Packed.pack (fun i => w[i]?.getD false) w.length

private theorem digit {w : List Bool} {i : Nat} (hi : i < w.length) :
    (number w).testBit i = w[i] := by
  simp [number, pack_bit, hi, List.getElem?_eq_getElem hi]

private theorem injective {u v : List Bool} (hlen : u.length = v.length) (h : number u = number v) :
    u = v := by
  apply List.ext_getElem hlen
  intro i hi hi'
  rw [← digit hi, ← digit hi', h]

private theorem read {e : Encoding} (w : List Bool) (start : e.start w = 0)
    {i : Nat} {v : Bool} (h : (e.data w)[i]? = some v) : e.row w i = v := by
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp h
  simp [Encoding.row, start, hi, List.get_eq_getElem, hv, show ¬ (i:Int) < 0 by omega]

private theorem zeros {block : Bool → List Bool} {b : Nat} (sz : (block false).length = b)
    (pos : 0 < b) {n i : Nat} (hi : i < n) :
    ((List.replicate n false).flatMap block)[i]? = some ((number (block false)).testBit (i%b)) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons]
    by_cases lt : i < b
    · have hl : i < (block false).length := by omega
      rw [List.getElem?_append_left hl, Nat.mod_eq_of_lt lt, digit hl, List.getElem?_eq_getElem hl]
    · rw [List.getElem?_append_right (by omega), sz, Nat.mod_eq_sub_mod (by omega), ih (by omega)]

variable {e : Encoding}

private theorem front (c : Layout e) {p : Nat} (positive : 0 < p) (divides : e.left.bits.length ∣ p)
    (a : Bool) :
    Front p (Packed.pack e.left.read p) c.width (number c.header) (number (c.block a))
      (number (c.block false)) (e.row (word a)) := by
  obtain ⟨tail, form⟩ := c.data (word a) (by exact List.cons_ne_nil _ _)
  simp only [word, List.flatMap_cons, List.append_assoc] at form
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [Encoding.row, c.start, if_pos (by omega),
      show (0 - (↑i-512) - 1 : Int).toNat = 511-i by omega, pack_bit, decide_eq_true (Nat.mod_lt _ positive)]
    simp [Period.read, Nat.mod_mod_of_dvd _ divides]
  · intro i hi
    apply read _ (c.start _)
    have lt : i < c.header.length := by rw [c.head]; exact hi
    rw [show e.data (word a) = _ from form, List.getElem?_append_left lt,
       List.getElem?_eq_getElem lt, digit lt]
  · intro i hi
    rw [show (5+(i:Int)) = ↑(5+i) by omega]
    apply read _ (c.start _)
    have lt : i < (c.block a).length := by rw [c.size]; exact hi
    rw [show e.data (word a) = _ from form, List.getElem?_append_right (by rw [c.head]; omega),
      c.head, Nat.add_sub_cancel_left, List.getElem?_append_left lt,
      List.getElem?_eq_getElem lt, digit lt]
  · intro i hi
    rw [show (5+(c.width:Int)+i) = ↑(5+c.width+i) by omega]
    apply read _ (c.start _)
    rw [show e.data (word a) = _ from form, List.getElem?_append_right (by rw [c.head]; omega),
      c.head, show 5+c.width+i-5 = c.width+i by omega,
      List.getElem?_append_right (by rw [c.size]; omega), c.size, Nat.add_sub_cancel_left]
    have h := zeros (c.size false) c.small (n := 513) (i := i) (by omega)
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose, h]

/-- The paired traces cover all five-bit patterns, even if the two
trailers are chosen independently. -/
theorem covers (c : Layout e) {p : Nat} (divides : e.left.bits.length ∣ p)
    (bg : Background p (Packed.pack e.left.read p)) (y : Row) :
    ∃ a, Shows (e.row (word a)) y := by
  have per : p = 3 ∨ p = 4 := bg.imp And.left And.left
  have head : number c.header < 32 := by
    unfold number
    rw [c.head]
    exact pack_lt _ 5
  have length (a : Bool) : number (c.block a) < 2^c.width := by
    unfold number
    rw [c.size]
    exact pack_lt _ _
  have diff : number (c.block false) ≠ number (c.block true) :=
    fun eq => c.distinct (injective (by rw [c.size, c.size]) eq)
  have input := front c (p := p) (by omega) divides
  rcases check_sound per c.small head (length false) (length true) diff (input false) (input true)
    (checked bg c.small c.large) y with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private theorem short (e : Encoding) (length : e.left.bits.length ≤ 4) :
    ∃ p, (p = 3 ∨ p = 4) ∧ e.left.bits.length ∣ p := by
  have pos := e.left.positive
  by_cases three : e.left.bits.length = 3
  · exact ⟨3, Or.inl rfl, by rw [three]; decide⟩
  refine ⟨4, Or.inr rfl, ?_⟩
  have cases : e.left.bits.length = 1 ∨ e.left.bits.length = 2 ∨ e.left.bits.length = 4 := by omega
  rcases cases with h | h | h <;> rw [h] <;> decide

private theorem reduce_four {u : Period} (divides : u.bits.length ∣ 4)
    (alt : Packed.pack u.read 4 = 5 ∨ Packed.pack u.read 4 = 10) :
    ∃ v : Period, (v.bits = [false,true] ∨ v.bits = [true,false]) ∧ v.read = u.read := by
  let v : Period := if Packed.pack u.read 4 = 5 then ⟨[true,false], by decide⟩
                     else ⟨[false,true], by decide⟩
  refine ⟨v, by unfold v; split <;> simp, ?_⟩
  funext n
  have four : u.read (n%4) = u.read n := by simp [Period.read, Nat.mod_mod_of_dvd _ divides]
  have bit := pack_bit u.read 4 (n%4)
  rw [decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, four] at bit
  rw [← bit]
  have cases : (n%4 = 0 ∧ n%2 = 0) ∨ (n%4 = 1 ∧ n%2 = 1) ∨
      (n%4 = 2 ∧ n%2 = 0) ∨ (n%4 = 3 ∧ n%2 = 1) := by omega
  rcases alt with a | a <;> rcases cases with h | h | h | h <;>
    simp [v, a, Period.read, h.1, h.2] <;> decide

/-- A fixed predicate of the five header cells cannot signal the marked
instruction correctly on every input to the pilot. No assumption about
a pass clock, slot decoder, right period or common trailer is needed. -/
theorem impossible (c : Layout e) (length : e.left.bits.length ≤ 4)
    (alarm : List Bool → Prop) : ¬ Quiet.Detects e.row 0 5 alarm := by
  obtain ⟨p, per, divides⟩ := short e length
  intro correct
  by_cases bg : Background p (Packed.pack e.left.read p)
  · obtain ⟨s, fire⟩ := (correct _).mp (Quiet.late 0)
    obtain ⟨a, t, _, eq⟩ := covers c divides bg
      (run (e.row (List.replicate 2 false ++ [true])) s)
    exact silent a ((correct _).mpr ⟨t, by rw [eq]; exact fire⟩)
  have bound := pack_lt e.left.read p
  unfold Background at bg
  have four : p = 4 := by
    rcases per with rfl | rfl
    · exact False.elim (bg (Or.inl ⟨rfl, bound⟩))
    · rfl
  subst p
  obtain ⟨v, alt, same⟩ := reduce_four divides (by omega)
  let e' := { e with left := v }
  have eq : e'.row = e.row := by
    funext w i
    simp [e', Encoding.row, same]
  have common : Quiet.Common e' := Quiet.common_prefix e' c.header c.block
    (by rw [c.size]; exact c.small) c.data
  exact Quiet.no_alternating (e := e') c.start alt common 0 5 alarm (eq.symm ▸ correct)

/-- Convert the repository's exact-pattern detector to a predicate of
the header, with an arbitrary offset and length inside the five cells. -/
private theorem fires_iff (d : Detector) (lo : 0 ≤ d.start)
    (hi : d.start + d.pattern.length ≤ 5) (x : Row) :
    d.fires x ↔ ∃ y, slice y 0 5 = slice x 0 5 ∧ d.fires y := by
  constructor
  · exact fun h => ⟨x, rfl, h⟩
  rintro ⟨y, eq, fires⟩ k
  let n := (d.start+k.val).toNat
  have lt : n < 5 := by unfold n; omega
  have site : 0 + (n : Int) = d.start+k.val := by unfold n; omega
  have h := congrArg (fun u : List Bool => u[n]?) eq
  have inY : n < (slice y 0 5).length := by simpa
  have inX : n < (slice x 0 5).length := by simpa
  simp only [List.getElem?_eq_getElem inX, List.getElem?_eq_getElem inY, get_slice,
    Option.some.injEq, site] at h
  exact h.symm.trans (fires k)

/-- The pass bridge cannot be instantiated on the pilot with this geometry
and a detector inside the header. This includes variable pass durations. -/
theorem no_construction (c : pilot.Construction (Y := List Bool) id) (layout : Layout c.enc)
    (length : c.enc.left.bits.length ≤ 4) (lo : 0 ≤ c.det.start)
    (hi : c.det.start + c.det.pattern.length ≤ 5) : False := by
  apply impossible layout length (fun w => ∃ y, slice y 0 5 = w ∧ c.det.fires y)
  intro w
  exact (c.correct w).trans (exists_congr (fun _ => fires_iff c.det lo hi _))

end Rule30.Plan.Header
