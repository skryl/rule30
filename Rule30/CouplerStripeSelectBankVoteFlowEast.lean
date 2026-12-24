import Rule30.CouplerStripeSelectBankVoteFlowChain

/-! The start and length of a transfer depend only on the
strict eastern continuation of its source. Earlier transfers can
therefore coexist with independent deeper operands. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right

variable {x y : Row} {r i : Int} (s : Shared r y x)
include s

theorem equalSearch (e : r≤i+1) (t n : Nat) : search y i t n=search x i t n := by
  induction n generalizing t with
  | zero => rw [search,search]
  | succ n ih => rw [search,search,s.after t _ e,ih (t+1)]

theorem equalDate (j : Int) (t n : Nat) (e : r≤site i n+2) :
    date y j i t n=date x j i t n := by
  induction n with
  | zero => rw [date,date]
  | succ n ih =>
    rw [nextSite] at e
    rw [date,date,ih (by omega)]
    dsimp only [wait]
    rw [equalSearch s (by omega)]

theorem equalPause (j : Int) (t n : Nat) (e : r≤site i n+1) :
    pause y j i t n=pause x j i t n := by
  rw [pause,pause,equalDate s _ _ _ (by omega),wait,wait,equalSearch s e]

theorem equalPhase (j : Int) (t n : Nat) (e : r≤site i n+1) :
    phase y j i t n=phase x j i t n := by
  rw [phase,phase,equalDate s _ _ _ (by omega),equalPause s _ _ _ e,
    mask,mask,s.after _ _ (by omega)]

theorem equalOutput (j : Int) (t n : Nat) (e : r≤site i n) :
    output y j i t n=output x j i t n := by
  rw [output,output,equalDate s _ _ _ (by omega),s.after _ _ e]

end Rule30.WriteChain.Select.Bank.Vote.Flow
