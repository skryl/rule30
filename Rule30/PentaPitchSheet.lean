import Rule30.PentaPitchPad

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

def position (c : Code Q) (q : Bool) (a : Token Q) := column q*c.size+c.pos a

theorem inside (c : Code Q) (q : Bool) (a : Token Q) : position c q a<5*c.size := by
  have := c.bound a
  cases q <;> simp [position,column] <;> omega

theorem linear (c : Code Q) (q : Bool) (a : Token Q) (i : Nat) :
    5*c.size*i+position c q a=whenAt c q i a := by
  rw [whenAt,Nat.add_mul,position,Nat.add_assoc,
      Nat.mul_assoc, Nat.mul_comm c.size i,Nat.mul_assoc]

def sheet (p : Program Q) (c : Code Q) (q : Bool) (u : Option (Token Q)) :=
  canvas (5*c.size) (position c q) (padded (emit p q u))

theorem extent1 (p : Program Q) (c : Code Q) (q : Bool) (u : Option (Token Q)) :
    (sheet p c q u).length=width c.size := by
  rw [sheet,canvasLength (inside _ _),four,width]
  omega

theorem erase1 (p : Program Q) (c : Code Q) (q : Bool) (u : Option (Token Q)) :
    strip (sheet p c q u)=emit p q u := by
  rw [sheet,erased,padStrip]


theorem sheetAt (p : Program Q) (c : Code Q) (q : Bool) (u : Option (Token Q))
    (a : Token Q) (h : Nat) :
    (sheet p c q u)[h]?=some (some a) ↔
      ∃i,(emit p q u)[i]?=some a ∧ h=whenAt c q i a := by
  rw [sheet,hit (inside _ _)]
  simp only [padAt,linear]


end Rule30.Penta.Pitch
