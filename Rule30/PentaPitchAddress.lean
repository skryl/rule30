import Rule30.PentaPitchEmit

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

def receive (R N k : Nat) := width R*(k+N)
def issued (R j h : Nat) := width R*j+h

theorem later (c : Code Q) {N : Nat} (n : 0<N) (k : Nat) :
    k<receive c.size N k := by
  have := c.large
  have a := Nat.le_mul_of_pos_left (k+N) (show 0<width c.size by rw [width];omega)
  rw [receive]
  omega

theorem separate (c : Code Q) (N k j : Nat) :
    receive c.size N k=receive c.size N j ↔ k=j := by
  have := c.large
  have l : 0<width c.size := by rw [width];omega
  exact ⟨fun e => Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left l e),fun e => by rw [e]⟩

theorem identify (c : Code Q) (u j : Nat) (r : Bool) (i : Nat) (a : Token Q) :
    c.index ((issued c.size j (whenAt c r i a)+c.size*u)%c.size)=some a := by
  rw [issued,width,Nat.add_mul_mod_self_left,Nat.mul_assoc,Nat.mul_left_comm,
    Nat.mul_add_mod,destination]

theorem admitTime (c : Code Q) (N j h : Nat) :
    receive c.size N (issued c.size j h)=width c.size*(N+width c.size*j+h) := by
  rw [receive,issued,Nat.add_comm _ N,Nat.add_assoc]


end Rule30.Penta.Pitch
