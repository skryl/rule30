import Rule30.PentaTernBatch

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
variable [DecidableEq Q] {p : Program Q}
variable {S : List (Label Q)} {a : Slot Q} {L : Tape Q}
variable {s₀ : Two.Config Q} {f : Points Q}

def date (s : Two.Config Q) : Nat → Nat
  | 0 => 0
  | k+1 => (start s).length+3*date s k

def count (s : Two.Config Q) : Nat → Nat
  | 0 => (start s).length
  | k+1 => 3*count s k

omit [DecidableEq Q] in
theorem positive (s : Two.Config Q) (k : Nat) : 0<count s k := by
  induction k with
  | zero => exact nonempty s
  | succ k ih => rw [count];omega

omit [DecidableEq Q] in
theorem reach (s : Two.Config Q) (k : Nat) :
    date s k+count s k=date s (k+1) := by
  induction k with
  | zero => simp [count,date]
  | succ k ih =>
    rw [count]
    conv => rhs;rw [date]
    conv => lhs;lhs;rw [date]
    omega

omit [DecidableEq Q] in
theorem grows (s : Two.Config Q) (k : Nat) : k≤date s k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [←reach]
    have := positive s k
    omega

omit [DecidableEq Q] in
theorem cover (s : Two.Config Q) (j : Nat) :
    ∃k i,j=date s k + i ∧ i<count s k := by
  induction j with
  | zero => exact ⟨0,0,rfl,positive _ _⟩
  | succ j ih =>
    obtain ⟨k,i,rfl,l⟩ := ih
    by_cases e : i+1=count s k
    · exact ⟨k+1,0,by rw [←reach];omega,positive _ _⟩
    exact ⟨k,i+1,rfl,by omega⟩


end Rule30.Penta.Tern
