import Rule30.PentaSpliceResult

namespace Rule30.Penta.Splice
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d e p : Bool}

abbrev Program := List (Bool × Bool)

def load : Program → Row → Row
  | [],y => y
  | (p,b)::u,y => deck p b (load u y)

def stateAt : Program → Bool → Bool
  | [],d => d
  | (p,b)::u,d => stateAt u (op p b d)

def walk (x : Row) (n : Nat) : Row := fun i => run x (65*n) (i-27*↑n)

theorem base (x : Row) : walk x 0=x := by funext i;simp [walk,run]

theorem tick (x : Row) (n : Nat) : walk x (n+1)=walk (turn x) n := by
  funext i
  unfold walk turn
  rw [Recurrent.translate,←run_add]
  congr 1 <;> omega

theorem position (x : Row) (n t : Nat) (i : Int) :
    run (walk x n) t i=run x (65*n+t) (i-27*↑n) := by
  unfold walk
  rw [Recurrent.translate,←run_add]

variable {u v : Program}

theorem chain (h : Held x (load (u++v) y) (state d)) :
    Held (walk x u.length) (load v y) (state (stateAt u d)) := by
  induction u generalizing x d with
  | nil =>
    rw [List.length_nil,base];exact h
  | cons e u ih =>
    obtain ⟨p,b⟩ := e
    rw [List.cons_append,load] at h
    rw [List.length_cons,tick,stateAt]
    exact ih (output h)


end Rule30.Penta.Splice
