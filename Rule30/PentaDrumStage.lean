import Rule30.PentaDrumRound

namespace Rule30.Penta.Drum
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove dual)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}
open Cord (Ready runPlain record play plain symbol step tap)
variable {z : Slot} {p q : Pair}

def start (A : Tape) := beginAt (Cord.seed [] []) false true (none :: A.map some) []

def count (P A : Tape) : Nat → Nat
  | 0 => A.length+1
  | k+1 => (P.length+3)*count P A k

def time (P A : Tape) : Nat → Nat
  | 0 => 0
  | k+1 => time P A k + count P A k

def pending (P A : Tape) : Nat → Bool
  | 0 => false
  | k+1 => (turns P ⟨0,A⟩ k).ones.isEmpty

theorem positive (P A : Tape) (k : Nat) : 0<count P A k := by
  induction k with
  | zero => exact Nat.succ_pos _
  | succ k ih => exact Nat.mul_pos (by omega : 0<P.length+3) ih

theorem initially (A : Tape) : ReadyAt (start A) (A.length+1) ⟨0,A⟩ false := by
  refine ⟨Cord.seed [] [],none :: A.map some,rfl,?_,?_,Cord.mounted [] []⟩
  · simp
  simp [remove,List.filterMap_map,Function.comp_def]

theorem stage (P A : Tape) (k : Nat) :
    ReadyAt (walk P (time P A k) (start A)) (count P A k)
      (turns P ⟨0,A⟩ k) (pending P A k) := by
  induction k with
  | zero => exact initially A
  | succ k ih =>
    rw [time,travel]
    exact arrive P ih (positive P A k)


end Rule30.Penta.Drum
