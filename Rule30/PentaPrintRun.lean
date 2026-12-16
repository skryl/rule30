import Rule30.PentaPrintRule

namespace Rule30.Penta.Print
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

def jobs (P A : Tape) := A.flatMap (job P)

def harvest (P : Tape) (x : Row) : Nat → Tape
  | 0 => []
  | n+1 => output x P ++ harvest P (stepBy x (cost P)) n

theorem jobLength (P A : Tape) : (jobs P A).length=cost P*A.length := by
  induction A with
  | nil => simp [jobs]
  | cons r A ih =>
    change (job P r ++ jobs P A).length=_
    rw [List.length_append,price,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem advance (h : Live x (job P r ++ v) y s) :
    Live (stepBy x (cost P)) v y (next s r) := by
  have g := h.execute
  rw [price,value] at g
  exact g

theorem fire (h : Live x (jobs P A ++ v) y s) :
    harvest P x A.length=(send P s A).ones ∧
    Live (stepBy x (cost P*A.length)) v y (send P s A).write := by
  induction A generalizing x s with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,initial]
    exact ⟨rfl,h⟩
  | cons r A ih =>
    change Live x ((job P r ++ jobs P A) ++ v) y s at h
    rw [List.append_assoc] at h
    obtain ⟨a,b⟩ := ih (advance h)
    rw [List.length_cons,harvest,placed h,a,Nat.mul_succ,Nat.add_comm,split]
    exact ⟨rfl,b⟩


end Rule30.Penta.Print
