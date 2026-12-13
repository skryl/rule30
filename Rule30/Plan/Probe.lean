import Rule30.Plan.ShortAlarm
import Rule30.Plan.Planes

/-! An executable finite-cone decision procedure for short alarms. -/
namespace Rule30.Plan.Probe
open Planes

/-- Drop the two sites whose next neighborhoods extend out of the cone. -/
def shrink : List Bool → List Bool
  | a :: b :: c :: u => localRule a b c :: shrink (b :: c :: u)
  | _ => []

private theorem shrink_slice (x : Row) (i : Int) (n : Nat) :
    shrink (slice x i (n+2)) = slice (step x) (i+1) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [slice, slice, slice, shrink, slice, ← ih]
    simp [slice, step]

/-- Does a pattern appear anywhere in time at the center of this cone? -/
def check (goal u : List Bool) : Nat → Bool
  | 0 => u == goal
  | n+1 => ((u.drop (n+1)).take goal.length == goal) || check goal (shrink u) n

def within (d : Detector) (x : Row) (n : Nat) :=
  check d.pattern (slice x (d.start-n) (d.pattern.length + 2*n)) n

private theorem at_zero (d : Detector) (x : Row) :
    slice x d.start d.pattern.length = d.pattern ↔ d.fires x := by
  constructor
  · intro h a
    have eq := congrArg (fun u => u[a.val]?) h
    have lt : a.val < (slice x d.start d.pattern.length).length := by simp
    simpa [List.getElem?_eq_getElem a.isLt, List.getElem?_eq_getElem lt, get_slice] using eq
  · intro fires
    apply List.ext_getElem (by simp)
    intro i hi hi'
    rw [get_slice]
    exact fires ⟨i,hi'⟩

private theorem current (x : Row) (i : Int) (n h : Nat) :
    ((slice x (i-h) (n + 2*h)).drop h).take n = slice x i n := by
  rw [slice_drop, Int.sub_add_cancel]
  apply List.ext_getElem
  · simp; omega
  intro k hk hk'
  rw [List.getElem_take, get_slice, get_slice]

theorem within_iff (d : Detector) (x : Row) (n : Nat) :
    within d x n = true ↔ ∃ t ≤ n, d.fires (run x t) := by
  induction n generalizing x with
  | zero => simp [within, check, run, at_zero]
  | succ n ih =>
    rw [within, check, current, Bool.or_eq_true, beq_iff_eq, at_zero,
        show d.pattern.length + 2*(n+1) = d.pattern.length + 2*n + 2 by omega, shrink_slice,
        show d.start-↑(n+1)+1 = d.start-n by omega]
    change (d.fires x ∨ within d (step x) n = true) ↔ _
    rw [ih]
    constructor
    · rintro (h | ⟨t, ht, hit⟩)
      · exact ⟨0, by omega, h⟩
      · exact ⟨1+t, by omega, by rw [run_add]; exact hit⟩
    · rintro ⟨t, ht, hit⟩
      cases t with
      | zero => exact .inl hit
      | succ t =>
        rw [show t+1 = 1+t by omega, run_add] at hit
        exact .inr ⟨t, by omega, hit⟩

def short (e : Encoding) (w : List Bool) (d : Detector)
    (_ : d.pattern = [false] ∨ d.pattern = [true] ∨ d.pattern = [true,true]) :=
  within d (e.row w) (21 * ShortAlarm.radius e w d.start)

theorem correct (e : Encoding) (w : List Bool) (d : Detector)
    (small : d.pattern = [false] ∨ d.pattern = [true] ∨ d.pattern = [true,true]) :
    short e w d small = true ↔ d.eventually (e.row w) :=
  (within_iff _ _ _).trans (ShortAlarm.bounded e w d small).symm

end Rule30.Plan.Probe
