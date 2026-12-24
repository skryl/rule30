import Rule30.CouplerStripeSelectBankVoteEastCadenceResult

/-! Read the live chain after a time translation by
using the translated row as a new mathematical origin. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

variable {x : Row} {i j : Int}

theorem search (x : Row) (i : Int) (s t n : Nat) :
    Flow.search x i (s+t) n=Flow.search (right x s) i t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [Flow.search,Flow.search,Switch.Register.add,Nat.add_assoc,ih]

theorem date (x : Row) (j i : Int) (s t n : Nat) :
    Flow.date x j i (s+t) n=s+Flow.date (right x s) j i t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Flow.nextDate,Flow.nextDate,Flow.pause,Flow.pause,ih,Flow.wait,Flow.wait,search]
    unfold Flow.endAt
    omega

theorem output (x : Row) (j i : Int) (s t n : Nat) :
    Flow.output x j i (s+t) n=Flow.output (right x s) j i t n := by
  rw [Flow.output,Flow.output,date,Switch.Register.add]

theorem pause (x : Row) (j i : Int) (s t n : Nat) :
    Flow.pause x j i (s+t) n=Flow.pause (right x s) j i t n := by
  rw [Flow.pause,Flow.pause,Flow.wait,Flow.wait,date,search]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler
