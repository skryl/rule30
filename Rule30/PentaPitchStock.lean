import Rule30.PentaPitchDevice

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

theorem widthLarge (c : Code Q) : 3≤width c.size := by
  have := c.large
  rw [width]
  omega

def stream (p : Program Q) (c : Code Q) (d : Token Q) : Device.Stream where
  op j := device c.size (control p c d j)
  progress := by intro j;rw [deviceCost c.large];have := widthLarge c;omega

def supply (p : Program Q) (c : Code Q) (d : Token Q) : Supply p c d where
  stock := (stream p c d).tape
  roll := by
    intro j
    rw [←deviceLoad]
    exact (stream p c d).supply j

def seed (p : Program Q) (c : Code Q) (d : Token Q) :=
  (stream p c d).input (phase false)

theorem loaded (p : Program Q) (c : Code Q) (d : Token Q) :
    Held (seed p c d) ((supply p c d).stock 0) (phase false) :=
  (stream p c d).start _

theorem earlier (c : Code Q) (s : Two.Config Q) {n : Nat}
    (l : ¬ n<(start c s).length) : (n-(start c s).length)/width c.size<n := by
  have := nonempty c s
  have := Nat.div_le_self (n-(start c s).length) (width c.size)
  omega


end Rule30.Penta.Pitch
