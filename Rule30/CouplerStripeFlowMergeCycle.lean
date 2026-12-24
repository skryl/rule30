import Rule30.CouplerStripeFlowMergeProgram

/-! A return of the initial eastern block replays every handoff
through its last guard. The chain may go beyond that finite block
after the programs finish. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
open Switch.Register (right Shared)
open Coupler.Stripe (Alt Gate)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (Cycle)

variable {x : Row} {i j r : Int} {n t u p : Nat}

theorem shiftSearch (c : Cycle x r p) (l : r≤i+1) (t n : Nat) :
    search x i (p+t) n=search x i t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [search,search,c.later t _ l,Nat.add_assoc p t 1,ih (t+1)]

theorem shiftDate (c : Cycle x r p) (l : r≤site i n+2) (j : Int) (t : Nat) :
    date x j i (p+t) n=p+date x j i t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nextSite] at l
    rw [date,date,ih (by omega),wait,wait,shiftSearch c (by omega),endAt,endAt]
    omega

theorem shiftFits {w : Nat → Bool} (c : Cycle x r p) (l : r≤site i n+1)
    (f : Fits x j i t n w) : Fits x j i (p+t) n w := by
  intro k h
  rw [pause,shiftDate c (by unfold site at *;omega),wait,
    shiftSearch c (by unfold site at *;omega)]
  exact f k h

theorem Together.shift (b : Together x j i t u n) (c : Cycle x r p) (l : r≤site i n+2) :
    Together x j i (p+t) (p+u) n := by
  intro v e g
  rw [show v=p+(v-p) by omega,shiftDate c l,shiftDate c l,b (v-p) (by omega) (by omega)]

theorem cycle (c : Cycle x (i+1) p) (n : Nat) (q : Nat) :
    Cycle x (site i n+1) (p*(2^n*q)) := by
  rw [←Nat.mul_assoc,show site i n+1=i+1-↑n by unfold site;omega]
  exact (c.extend n).times q

theorem patched {y : Row} (c : Cycle x (i+1) p) (s : Shared (i+1) y x) :
    Cycle y (i+1) p := fun r l =>
  (s.after p _ l).trans ((c r l).trans (s r l).symm)

end Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
