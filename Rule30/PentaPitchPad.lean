import Rule30.PentaPitchCanvas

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

def padded (w : List α) := w.map some ++ blank α (4-w.length)

theorem padAt (w : List α) (i : Nat) (a : α) :
    (padded w)[i]?=some (some a) ↔ w[i]?=some a := by
  by_cases h : i<w.length
  · rw [padded,List.getElem?_append_left (by rwa [List.length_map]),List.getElem?_map]
    cases w[i]? <;> simp
  rw [padded,List.getElem?_append_right (by rw [List.length_map];omega),
    List.getElem?_eq_none (show w.length≤i by omega)]
  simp only [clear,reduceCtorEq]

theorem stripMap (w : List α) : strip (w.map some)=w := by
  induction w with
  | nil => rfl
  | cons x w ih => exact congrArg (x :: ·) ih

theorem padStrip (w : List α) : strip (padded w)=w := by
  rw [padded,stripSum,stripMap,stripBlank,List.append_nil]

def emit (p : Program Q) (q : Bool) : Option (Token Q) → List (Token Q)
  | none => []
  | some a => Triad.emit p q a

theorem four (p : Program Q) (q : Bool) (u : Option (Token Q)) :
    (padded (emit p q u)).length=4 := by
  have l : (emit p q u).length≤3 := by
    cases u with
    | none => exact Nat.zero_le _
    | some a => exact Triad.limit p q a
  rw [padded,List.length_append,List.length_map,widthBlank]
  omega


end Rule30.Penta.Pitch
