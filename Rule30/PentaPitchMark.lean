import Rule30.PentaPitchAddress

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}
open Triad (Token)
open Counter (Program)
variable {Q : Type} {p : Program Q}
variable {α : Type} {u : Option α} {a : α} {L : List (Option α)}

def blank (α : Type) (n : Nat) : List (Option α) := List.replicate n none
def strip (L : List (Option α)) := L.filterMap id

theorem widthBlank (n : Nat) : (blank α n).length=n := List.length_replicate

theorem stripBlank (n : Nat) : strip (blank α n)=[] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blank,List.replicate_succ]
    exact ih

theorem stripSum (L K : List (Option α)) : strip (L++K)=strip L++strip K :=
  List.filterMap_append

/-- Place a single mark, or leave the entire group blank. -/
def mark (n : Nat) (f : α → Nat) : Option α → List (Option α)
  | none => blank α n
  | some a => blank α (f a) ++ some a :: blank α (n-f a-1)

theorem markLength {n : Nat} {f : α → Nat} (h : ∀a,f a<n) (u : Option α) :
    (mark n f u).length=n := by
  cases u with
  | none => exact widthBlank _
  | some a =>
    have := h a
    rw [mark,List.length_append,List.length_cons,widthBlank,widthBlank]
    omega

theorem markOne (n : Nat) (f : α → Nat) (u : Option α) :
    strip (mark n f u)=u.toList := by
  cases u with
  | none => exact stripBlank _
  | some a =>
    rw [mark,stripSum,stripBlank,List.nil_append]
    change a :: strip (blank α _)=[a]
    rw [stripBlank]


theorem clear (n k : Nat) : (blank α n)[k]?≠some (some a) := by
  rw [blank,List.getElem?_replicate]
  split <;> simp

theorem markRead (n : Nat) (f : α → Nat) (u : Option α) (k : Nat) (a : α) :
    (mark n f u)[k]?=some (some a) ↔ u=some a ∧ k=f a := by
  cases u with
  | none => simp [mark,clear]
  | some z =>
    rw [mark]
    by_cases l : k<f z
    · rw [List.getElem?_append_left (by rwa [widthBlank])]
      simp only [clear,false_iff,Option.some.injEq]
      rintro ⟨rfl,e⟩;omega
    rw [List.getElem?_append_right (by rw [widthBlank];omega),widthBlank]
    by_cases e : k=f z
    · subst k
      simp
      exact congrArg f
    have r : 0<k-f z := by omega
    rw [show k-f z=k-f z-1+1 by omega,List.getElem?_cons_succ]
    simp only [clear,false_iff,Option.some.injEq]
    rintro ⟨rfl,g⟩;omega


end Rule30.Penta.Pitch
