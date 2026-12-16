import Rule30.PentaPitchBatch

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
variable {α : Type} {u : Option α} {a : α} {L : List (Option α)}
variable {c : Code Q} {d : Token Q} {s₀ : Two.Config Q} {w : Supply p c d} {f : Points}

def date (c : Code Q) (s : Two.Config Q) : Nat → Nat
  | 0 => 0
  | k+1 => (start c s).length+width c.size*date c s k

def count (c : Code Q) (s : Two.Config Q) : Nat → Nat
  | 0 => (start c s).length
  | k+1 => width c.size*count c s k

theorem positive (c : Code Q) (s : Two.Config Q) (k : Nat) : 0<count c s k := by
  induction k with
  | zero => exact nonempty c s
  | succ k ih => rw [count];exact Nat.mul_pos (by have := c.large;rw [width];omega) ih

theorem reach (c : Code Q) (s : Two.Config Q) (k : Nat) :
    date c s k+count c s k=date c s (k+1) := by
  induction k with
  | zero => simp [count,date]
  | succ k ih =>
    rw [count]
    conv => rhs;rw [date]
    conv => lhs;lhs;rw [date]
    rw [Nat.add_assoc,←Nat.mul_add,ih]

theorem grows (c : Code Q) (s : Two.Config Q) (k : Nat) : k≤date c s k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [←reach]
    have := positive c s k
    omega

theorem cover (c : Code Q) (s : Two.Config Q) (j : Nat) :
    ∃k i,j=date c s k + i ∧ i<count c s k := by
  induction j with
  | zero => exact ⟨0,0,rfl,positive _ _ _⟩
  | succ j ih =>
    obtain ⟨k,i,rfl,l⟩ := ih
    by_cases e : i+1=count c s k
    · exact ⟨k+1,0,by rw [←reach];omega,positive _ _ _⟩
    exact ⟨k,i+1,rfl,by omega⟩

end Rule30.Penta.Pitch
