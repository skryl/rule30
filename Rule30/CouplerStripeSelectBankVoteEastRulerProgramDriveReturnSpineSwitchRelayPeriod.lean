import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayMachine

/-! The first n calibrated instructions recur together
after 65536 times four to the n ticks. Unrelated later
table entries can be present. At intervening visits the
same physical relay uses the current operand pairs. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


variable {x : Row} {j i : Int} {t : Nat}

theorem rebaseDate (x : Row) (j i : Int) (u t n : Nat) :
    date x j i (u+t) n=u+date (right x u) j i t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [date,date,ih,Flow.wait,Flow.wait,Ruler.search]
    omega

theorem rebaseState (x : Row) (j i : Int) (u t n : Nat) :
    state x j i (u+t) n=state (right x u) j i t n := by
  rw [state,state,rebaseDate,port,port,Switch.Register.add]

theorem rebase (x : Row) (j i : Int) (u t n : Nat) :
    entry x j i (u+t) n=entry (right x u) j i t n := by
  dsimp only [entry]
  rw [rebaseState,wait,wait,Flow.wait,Flow.wait,rebaseDate,Ruler.search]

theorem initialCycle (r : Machine) (us : List Table) :
    Cycle (board r us) (-38) 65536 := by
  have h := suffix r us
  have a := Machine.live h 8
  rw [show (8:Nat)=0+8 by rfl,Machine.eight h 0] at a
  have y := Machine.live h 0
  intro i l
  have e := a (i+38).toNat
  rw [←y,show (-38:Int)+↑(i+38).toNat=i by omega,
    show (8192*(0+8):Nat)=65536 by decide,Nat.mul_zero,same,start] at e
  exact e

def span (n : Nat) := 65536*4^n

theorem repeats (r : Machine) (us : List Table) (n m : Nat) :
    let x := board r us
    let t := span n*m+988
    date x 0 (-38) t n=span n*m+date x 0 (-38) 988 n ∧
    (∀k,k≤n → output x 0 (-38) t k=output x 0 (-38) 988 k) ∧
    (∀k (e : k<us.length),k<n → entry x 0 (-38) t k=us[k]) := by
  have h : Cycle (board r us) (site (-38) n) (span n*m) :=
    ((initialCycle r us).blocks (by decide) n).times m
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [rebaseDate,dateEq h (by omega)]
  · intro k l
    rw [output,rebaseState]
    exact sourceEq h (by unfold site;omega)
  intro k e l
  rw [rebase,entryEq h (by unfold site;omega),loadedPrefix _ _ _ e]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay
