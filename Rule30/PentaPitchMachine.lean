import Rule30.PentaPitchFlow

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
variable {X : Wire.Film}

/-- The auxiliary line is explicit in the state. No slot number,
time, symbol, carry or program counter is supplied to the update. -/
abbrev Machine := Row × Line

def tick (p : Program Q) (c : Code Q) (d : Token Q) (L : Nat) (a : Machine) : Machine :=
  let z := Wire.Train.step L (scanner p c d) a.1 a.2
  (drive c (step a.1) z,z)

def boot (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q) : Machine :=
  let z := Wire.Train.installed (width c.size) (start c s).length (input c s)
  (drive c (seed p c d) z,z)

def loop (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q) :
    Nat → Machine
  | 0 => boot p c d s
  | t+1 => tick p c d (Wire.delay (width c.size) (start c s).length) (loop p c d s t)

theorem firstRow (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q) :
    before c (play p c d s) 0=seed p c d := by
  funext i
  rw [before,play,if_pos rfl,drift,Nat.mul_zero]
  simp


theorem system (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q)
    (l : 10≤c.size) (t : Nat) :
    let X := film c (play p c d s)
    loop p c d s t=(X t,line p c d s X t) := by
  dsimp only
  induction t with
  | zero =>
    have a := accepts (actual p c d s) l 0
    rw [firstRow,Nat.mul_zero] at a
    exact Prod.ext a rfl
  | succ t ih =>
    rw [loop,ih]
    exact Prod.ext (flowing (actual _ _ _ _) l t) rfl


end Rule30.Penta.Pitch
