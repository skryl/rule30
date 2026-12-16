import Rule30.PentaPitchSeed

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

def slide (v : Nat → α) (j : Nat) : Nat → List α
  | 0 => []
  | n+1 => v j :: slide v (j+1) n

theorem join (v : Nat → α) (j n m : Nat) :
    slide v j (n+m)=slide v j n ++ slide v (j+n) m := by
  induction n generalizing j with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [Nat.succ_add,slide,slide,ih,List.cons_append,show j+1+n=j+n.succ by omega]

theorem extSlide {v : Nat → Option α} {j : Nat} {L : List (Option α)}
    (h : ∀i,i<L.length → ∀a,v (j+i)=some a ↔ L[i]?=some (some a)) :
    slide v j L.length=L := by
  induction L generalizing j with
  | nil => rfl
  | cons u L ih =>
    rw [List.length_cons,slide,List.cons.injEq]
    constructor
    · have l : ∀a,v j=some a ↔ u=some a := by
        intro a
        simpa only [List.getElem?_cons_zero,Nat.add_zero,Option.some.injEq] using
          h 0 (Nat.zero_lt_succ _) a
      cases u with
      | none =>
        cases e : v j with
        | none => rfl
        | some a => exact ((by simp : (none : Option α)≠some a) ((l a).mp e)).elim
      | some a => exact (l a).mpr rfl
    apply ih
    intro i l a
    rw [show j+1+i=j+(i+1) by omega]
    exact h _ (Nat.succ_lt_succ l) a


end Rule30.Penta.Pitch
