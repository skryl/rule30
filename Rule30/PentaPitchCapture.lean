import Rule30.PentaTernIsolation
import Rule30.TwoFiveDevice

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Control (Dense.load)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}

def zeros (n : Nat) : Bits := List.replicate n false

def saved (q b : Bool) : Digit :=
  if b then if q then 3 else 2 else phase q

def column (r : Bool) : Nat := if r then 2 else 4

theorem addZeros (u v : Nat) : zeros (u+v)=zeros u ++ zeros v := by
  induction u with
  | zero => rw [Nat.zero_add];rfl
  | succ u ih =>
    rw [Nat.succ_add,zeros,List.replicate_succ,←zeros,ih];rfl

theorem zeroCycle (k : Nat) (s : Digit) : eval (zeros (5*k)) s=s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,addZeros,compose,ih]
    exact Tern.identity _

theorem remember (q b : Bool) (k : Nat) :
    eval (b::zeros (4+5*k)) (phase q)=saved q b := by
  rw [eval,addZeros,compose,zeroCycle]
  cases b <;> cases q <;> rfl

theorem select (q b r : Bool) (k : Nat) :
    Cord.beam false (eval (b::zeros (column r - 1 + 5*k)) (phase q))=
      (b && decide (q=r)) := by
  rw [eval,addZeros,compose,zeroCycle]
  cases b <;> cases q <;> cases r <;> rfl


end Rule30.Penta.Pitch
