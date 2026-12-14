import Rule30.Quad.CommandPairCause

/-!
Finite pieces of a cyclic command stream. Supplying a list of
commands before a tape preserves the entire incoming interface.
The packed transition acts on every digit to the right.
-/
namespace Rule30.Quad.Command.Stream
open Motion (Tape)
open Compact (Suffix)
open Fresh (assign)

def wire : List Op → Tape → Tape
  | [],v => v
  | o::s,v => controller o (wire s v)

def advance (a : Nat) : List Op → Nat
  | [] => a
  | o::s =>
    match fast o a with
    | 0 => advance 0 s
    | k+1 => advance (k+1) s

theorem step (o : Op) (s : List Op) (a : Nat) :
    advance a (o::s)=advance (fast o a) s := by
  rw [advance];cases fast o a <;> rfl

theorem join (s t : List Op) (a : Nat) :
    advance a (s++t)=advance (advance a s) t := by
  induction s generalizing a with
  | nil => rfl
  | cons o s ih => rw [List.cons_append,step,step,ih]

theorem linked (s t : List Op) (v : Tape) :
    wire (s++t) v=wire s (wire t v) := by
  induction s with
  | nil => rfl
  | cons o s ih => rw [List.cons_append,wire,wire,ih]

theorem connected (s : List Op) (v : Tape) :
    (circuit s).run v=wire s v := by
  induction s with
  | nil => rfl
  | cons o s ih => rw [circuit,FiniteDriver.Machine.combine,ih,execute,wire]

theorem cyclic (P : Program) : P.wire=wire P.ops P.wire := by
  rw [←connected]
  exact ((circuit _).fixed P.delay).symm

variable {x : Row} {p : Bool} {v : Tape} {s : List Op} {a : Nat}

theorem passage (h : Input x (wire s v) p) :
    ∃ b, Input (run x (s.length*272)) v b := by
  induction s generalizing x p with
  | nil => exact ⟨p,h⟩
  | cons o s ih =>
    rw [wire] at h
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,run_add]
    exact ih h.round

theorem packed (h : Input x (wire s v) p) (z : Suffix x 1 a) :
    Suffix (run x (s.length*272)) 1 (advance a s) := by
  induction s generalizing x p a with
  | nil => exact z
  | cons o s ih =>
    rw [wire] at h
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,run_add,step]
    exact ih h.round (h.fast z)

end Rule30.Quad.Command.Stream
