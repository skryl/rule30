import Rule30.TransitPhysical
import Rule30.TransitFullGate

/-!
An equality of block labels preserved by all physical east exteriors
is automatically preserved by arbitrary strip controls of the same
duration. The only exteriors needed here are blank and one-cell seeds.

The controls are a proof device. An arbitrary control history is not
asserted to occur on a single physical orbit.
-/

namespace Rule30.BlockTrace
open Arithmetic Transit

variable {α : Type} {m p : Nat} {d : Tape → α}

/-- Labels inspect just the first m bits, east to west. -/
def Local (m : Nat) (d : Tape → α) : Prop :=
  ∀ ⦃x y⦄, Agree m x y → d x = d y

/-- Equality survives a physical p-tick evolution with a common exterior. -/
def Stable (p : Nat) (d : Tape → α) : Prop :=
  ∀ (z : X) (x y : Tape), d x = d y →
    d (scan (path z p) x) = d (scan (path z p) y)

def Respects (d : Tape → α) (w : Word) : Prop :=
  ∀ x y, d (scan w x) = d (scan w y) ↔ d x = d y

theorem reversible (loc : Local m d) (w : Word)
    (h : ∀ x y, d x = d y → d (scan w x) = d (scan w y)) : Respects d w := by
  have rep (n : Nat) (x y : Tape) (a : d x = d y) :
      d (iterate (scan w) n x) = d (iterate (scan w) n y) := by
    induction n with
    | zero => exact a
    | succ n ih => exact h _ _ ih
  refine fun x y => ⟨fun a => ?_,h x y⟩
  have back (t : Tape) : d (iterate (scan w) (2^m-1) (scan w t)) = d t := by
    have e := (packet w).exponent m t
    have pos : 0 < 2^m := Nat.pow_pos (by decide)
    rw [show 2^m = 1+(2^m-1) by omega,iterate_add] at e
    exact loc e
  exact (back _).symm.trans ((rep _ _ _ a).trans (back _))

def pulse (n : Nat) : X :=
  ⟨fun i => decide (n = i), n+1, fun i hi => decide_eq_false (by omega)⟩

/-- The earliest possible nonzero on the west side is an actual one. -/
theorem arrival (n t i : Nat) (h : i+2*t ≤ n) :
    (steps (pulse n) t).val i = decide (i+2*t = n) := by
  induction t generalizing i with
  | zero => simp [steps,pulse,eq_comm]
  | succ t ih =>
    change ((steps (pulse n) t).val i ^^
      ((steps (pulse n) t).val (i+1) || (steps (pulse n) t).val (i+2))) = _
    rw [ih i (by omega),ih (i+1) (by omega),ih (i+2) (by omega),
      decide_eq_false (by omega : i+2*t ≠ n),
      decide_eq_false (by omega : i+1+2*t ≠ n),
      show i+2+2*t=i+2*(t+1) by omega]
    simp

def blank (t : Nat) : Word := List.replicate t (false,false)

theorem blank_path (t : Nat) : path zero t = blank t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : next zero = zero := by apply Subtype.ext; rfl
    rw [path,e,ih]
    rfl

theorem blank_scan (t : Nat) (x : Tape) :
    scan (blank t) x = iterate (act (false,false)) t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [show blank (t+1) = (false,false)::blank t by rfl]
    change scan (blank t) (act (false,false) x) = _
    rw [ih]
    simpa [Nat.add_comm] using (iterate_add (act (false,false)) 1 t x).symm

theorem blank_onto (t : Nat) (x : Tape) : ∃ y, scan (blank t) y = x := by
  induction t with
  | zero => exact ⟨x,rfl⟩
  | succ t ih =>
    obtain ⟨y,e⟩ := ih
    exact ⟨Controlled.prev y,by
      change scan (blank t) (Controlled.root (Controlled.prev y)) = _
      rw [Controlled.redo,e]⟩

private theorem first_key (t : Nat) (s : Signal) :
    ∃ z, path z t = blank t ∧ act (key (steps z t)) = act s := by
  have before (n : Nat) (h : 2*t ≤ n) : path (pulse n) t = blank t := by
    rw [← blank_path]
    apply Near.path
    exact fun i hi => decide_eq_false (by omega : n ≠ i)
  rcases s with ⟨a,b⟩
  cases a
  · cases b
    · have e : steps zero t = zero := by
        clear before
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [steps,ih]
          apply Subtype.ext
          rfl
      exact ⟨zero,blank_path t,by rw [e];rfl⟩
    · refine ⟨pulse (2*t+1),before _ (by omega),?_⟩
      unfold key
      rw [arrival _ _ _ (by omega),arrival _ _ _ (by omega),
        decide_eq_false (by omega : 0+2*t ≠ 2*t+1),
        decide_eq_true (by omega : 1+2*t = 2*t+1)]
  · refine ⟨pulse (2*t),before _ (by omega),?_⟩
    unfold key
    rw [arrival _ _ 0 (by omega),decide_eq_true (by omega : 0+2*t = 2*t)]
    funext x i
    match i with
    | 0 => simp [act,drive]
    | 1 => rfl
    | _+2 => rfl

private theorem swap_suffix {r v u w : Word} (a : Respects d (r++v))
    (b : Respects d (w++v)) (c : Respects d (w++u))
    (onto : ∀ t, ∃ z, scan w z = t) : Respects d (r++u) := by
  intro x y
  obtain ⟨x',e⟩ := onto (scan r x)
  obtain ⟨y',f⟩ := onto (scan r y)
  have cv := c x' y'
  have bv := b x' y'
  have av := a x y
  simp only [scan_append,e,f] at cv bv av ⊢
  exact cv.trans (bv.symm.trans av)

theorem all_words (loc : Local m d) (h : Stable p d)
    (w : Word) (len : w.length = p) : Respects d w := by
  have suffix (u : Word) (t : Nat) (e : t+u.length=p) :
      Respects d (blank t ++ u) := by
    generalize l : u.length = n
    induction n generalizing u t with
    | zero =>
      obtain rfl := List.eq_nil_of_length_eq_zero l
      simp only [List.length_nil,Nat.add_zero] at e
      rw [List.append_nil,e,← blank_path]
      exact reversible loc _ (h zero)
    | succ n ih =>
      match u with
      | [] => simp at l
      | s::u =>
        simp only [List.length_cons] at e l
        obtain ⟨z,k,g⟩ := first_key t s
        let v := path (steps z (t+1)) u.length
        have vl : v.length = u.length := by
          have hl (x : X) (n : Nat) : (path x n).length = n := by
            induction n generalizing x with
            | zero => rfl
            | succ n hind => simp [path,hind]
          exact hl _ _
        have a : Respects d ((blank t ++ [s]) ++ v) := by
          have b := reversible loc _ (h z)
          rw [show p = t+1+u.length by omega,path_add,path_add z t 1,k] at b
          intro x y
          specialize b x y
          simp only [path,scan_append] at b ⊢
          change d (scan v (act (key (steps z t)) (scan (blank t) x))) =
            d (scan v (act (key (steps z t)) (scan (blank t) y))) ↔ _ at b
          rw [g] at b
          exact b
        rw [show blank t ++ s::u = (blank t ++ [s]) ++ u by simp]
        exact swap_suffix a (ih v (t+1) (by omega) (by omega))
          (ih u (t+1) (by omega) (by omega)) (blank_onto (t+1))
  simpa [blank] using suffix w 0 (by omega)

end Rule30.BlockTrace
