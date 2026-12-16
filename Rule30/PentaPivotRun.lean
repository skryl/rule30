import Rule30.PentaPivotGate

namespace Rule30.Penta.Pivot
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c e : Bool} {m n a : Nat}
abbrev Word := List Bool

def load : Word → Row → Row
  | [],y => y
  | b::u,y => deck b (load u y)

def eval : Word → Digit → Digit
  | [],d => d
  | b::u,d => eval u (action b d)

def walk (x : Row) (n : Nat) : Row := fun i => run x (52*n) (i-21*↑n)

theorem base (x : Row) : walk x 0=x := by funext i;simp [walk,run]

theorem tick (x : Row) (n : Nat) : walk x (n+1)=walk (turn x) n := by
  funext i
  unfold walk turn
  rw [Recurrent.translate,←run_add]
  congr 1 <;> omega

theorem position (x : Row) (n t : Nat) (i : Int) :
    run (walk x n) t i=run x (52*n+t) (i-21*↑n) := by
  unfold walk
  rw [Recurrent.translate,←run_add]

variable {u v : Word}

theorem chain (h : Held x (load (u++v) y) s) :
    Held (walk x u.length) (load v y) (eval u s) := by
  induction u generalizing x s with
  | nil =>
    rw [List.length_nil,base];exact h
  | cons b u ih =>
    rw [List.cons_append,load] at h
    rw [List.length_cons,tick,eval]
    exact ih (apply h)

theorem compose (u v : Word) (s : Digit) : eval (u++v) s=eval v (eval u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,eval,ih,eval]

theorem distinct (u : Word) (a : s≠t) : eval u s≠eval u t := by
  induction u generalizing s t with
  | nil => exact a
  | cons b u ih => exact ih (mt (injective b s t) a)

theorem affected (h : Held x (load (b::(u++v)) y) s) :
    Held (walk (turn x) u.length) (load v y) (eval u (action b s)) ∧
    Held (walk (flip x) u.length) (load v y) (eval u (changed b s)) ∧
    eval u (action b s)≠eval u (changed b s) :=
  ⟨chain (apply h),chain (causal h),distinct u (effective b s)⟩

end Rule30.Penta.Pivot
