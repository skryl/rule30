import Rule30.PentaPitchStock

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
variable {c : Code Q} {d : Token Q} {s₀ : Two.Config Q} {w : Supply p c d} {f : Points}

def copy (p : Program Q) (c : Code Q) (d : Token Q) (j h : Nat) (a : Row × Bool) :=
  mask p c d j h && tap a.1 a.2 h

def play (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q)
    (n : Nat) : Row × Bool :=
  let x := if n=0 then seed p c d else
    let a := play p c d s (n-1)
    next c.size a.1 a.2
  let b := if n<(start c s).length then (start c s)[n]?.join.isSome else
    let k := n-(start c s).length
    let j := k/width c.size
    copy p c d j (k%width c.size) (play p c d s j)
  (x,b)
termination_by n
decreasing_by
  all_goals first | omega | exact earlier c s (by assumption)

theorem entry (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q)
    (j : Nat) (l : j<(start c s).length) :
    (play p c d s j).2=true ↔ ∃a,(start c s)[j]?=some (some a) := by
  rw [play,if_pos l]
  dsimp only
  cases (start c s)[j]? with
  | none => simp
  | some u => cases u <;> simp


end Rule30.Penta.Pitch
