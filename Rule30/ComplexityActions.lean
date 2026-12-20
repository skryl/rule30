/-!
The five pulse profiles used by the passive branching program.
An instruction has a destination and a delay measured in twelve-tick pulses.
-/
namespace Rule30.Complexity.Actions

abbrev Cell := Fin 5

def xp : Cell → Cell
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | _ => 0

def yp : Cell → Cell
  | 0 => 2
  | 1 => 1
  | 2 => 3
  | 3 => 0
  | _ => 4

def xg : Cell → Nat
  | 0 => 42
  | 1 => 42
  | 2 => 41
  | 3 => 42
  | _ => 41

def yg : Cell → Nat
  | 0 => 122
  | 1 => 122
  | 2 => 119
  | 3 => 121
  | _ => 119


inductive Gate
  | X
  | Y
  deriving DecidableEq, Repr

def perm : Gate → Cell → Cell
  | .X => xp
  | .Y => yp

def gain : Gate → Cell → Nat
  | .X => xg
  | .Y => yg

def size : Gate → Nat
  | .X => 690
  | .Y => 2018

def run : List Gate → Cell → Cell
  | [], i => i
  | g::w, i => run w (perm g i)

def pulses : List Gate → Cell → Nat
  | [], _ => 0
  | g::w, i => gain g i + pulses w (perm g i)

def width : List Gate → Nat
  | [] => 0
  | g::w => size g + width w

theorem run_append (u v : List Gate) (i : Cell) :
    run (u++v) i = run v (run u i) := by
  induction u generalizing i with
  | nil => rfl
  | cons g u ih => exact ih (perm g i)

theorem pulses_append (u v : List Gate) (i : Cell) :
    pulses (u++v) i = pulses u i + pulses v (run u i) := by
  induction u generalizing i with
  | nil => simp [pulses, run]
  | cons g u ih => rw [List.cons_append, pulses, ih, pulses, run, Nat.add_assoc]

theorem width_append (u v : List Gate) :
    width (u++v) = width u + width v := by
  induction u with
  | nil => simp [width]
  | cons g u ih => rw [List.cons_append, width, ih, width, Nat.add_assoc]

end Rule30.Complexity.Actions
