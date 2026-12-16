import Rule30.PentaPitchIndex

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

def whenAt (c : Code Q) (r : Bool) (i : Nat) (a : Token Q) :=
  (5*i+column r)*c.size + c.pos a

theorem bounded (c : Code Q) (r : Bool) (l : i<3) (a : Token Q) :
    whenAt c r i a<15*c.size := by
  have f : column r≤4 := by cases r <;> decide
  have u := Nat.mul_le_mul_right c.size (show 5*i+column r≤14 by omega)
  have := c.bound a
  unfold whenAt
  omega

theorem aligned (c : Code Q) (r : Bool) (i : Nat) (a : Token Q) :
    whenAt c r i a%5=column r := by
  have l : column r<5 := by cases r <;> decide
  rw [whenAt,Nat.add_mod,c.spacing,Nat.add_zero,Nat.mod_mod,Nat.mul_mod,c.stride,
    Nat.mul_one,Nat.mod_mod]
  omega

theorem destination (c : Code Q) (r : Bool) (i : Nat) (a : Token Q) :
    c.index (whenAt c r i a%c.size)=some a := by
  rw [whenAt,Nat.mul_comm _ c.size,Nat.mul_add_mod,Nat.mod_eq_of_lt (c.bound _),c.recover]


end Rule30.Penta.Pitch
