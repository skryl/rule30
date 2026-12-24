import Rule30.CouplerStripeSelectBankVoteFlowSearch
import Rule30.CouplerStripeSelectBankVoteFlowTransfer

/-! Every emitted bit is already the source of the next
gate. The transfer index decreases by one on every handoff. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right

def site (i : Int) (n : Nat) := i-↑n

def date (x : Row) (j i : Int) (t : Nat) : Nat → Nat
  | 0 => t
  | n+1 =>
    let s := date x j i t n
    endAt s (wait x j (site i n) s)

def pause (x : Row) (j i : Int) (t n : Nat) :=
  wait x j (site i n) (date x j i t n)

def output (x : Row) (j i : Int) (t n : Nat) :=
  right x (date x j i t n) (site i n)

def operand (x : Row) (j i : Int) (t n : Nat) :=
  right x (date x j i t n) (site i n-1)

def phase (x : Row) (j i : Int) (t n : Nat) :=
  mask x (site i n) (date x j i t n) (pause x j i t n)

theorem nextSite (i : Int) (n : Nat) : site i (n+1)=site i n-1 := by unfold site;omega

theorem nextDate (x : Row) (j i : Int) (t n : Nat) :
    date x j i t (n+1)=endAt (date x j i t n) (pause x j i t n) := by
  rw [date,pause]

theorem increasing (x : Row) (j i : Int) (t n : Nat) :
    date x j i t n<date x j i t (n+1) := by
  rw [nextDate,endAt]
  omega

variable {x : Row} {i j : Int} (h : Beacon x j) (l : i+1<j)
include h l

theorem issued (t n : Nat) :
    Transfer x (site i n) (date x j i t n) (pause x j i t n) :=
  transfer (due h (by unfold site;omega) _)

theorem cnot (t n : Nat) :
    output x j i t (n+1)=(operand x j i t n ^^ output x j i t n) := by
  rw [output,nextDate,nextSite]
  exact (issued h l t n).copied

theorem choice (t n : Nat) :
    pause x j i t (n+1)=0 ↔ output x j i t n=phase x j i t n := by
  have u := (issued h l t (n+1)).toFirst
  rw [nextDate,nextSite] at u
  exact branch (issued h l t n) u

end Rule30.WriteChain.Select.Bank.Vote.Flow
