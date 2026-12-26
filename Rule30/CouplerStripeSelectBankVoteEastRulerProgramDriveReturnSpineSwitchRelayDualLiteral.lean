import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayDualPair

/-! A particularly simple subfamily has three independent
literal pins. The pin at minus 41 decides which of the
two launches reads the pin at minus 43. Both launches
use the destination at minus 44. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay.Dual
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def wire (i : Bool) : Table := ⟨i,!i⟩
def data (i a b : Bool) : Table := ⟨!b ^^ (a ^^ i),!b⟩
def panel (i a b : Bool) := row (wire i) (data i a b)

theorem codeWord (i a b : Bool) :
    code (wire i) (data i a b)=0x10000ef41064+8*i.toNat+2*a.toNat+b.toNat := by
  decide +revert +kernel

theorem cellWord (i a b : Bool) (k : Fin 45) :
    (code (wire i) (data i a b)).testBit k.val=
      (if k.val=3 then i else if k.val=1 then a else if k.val=0 then b
        else (code (wire false) (data false false false)).testBit k.val) := by
  cases i <;> cases a <;> decide +revert +kernel

theorem literal (i a b : Bool) (j : Int) :
    panel i a b j=(if j= -41 then i else if j= -43 then a else if j= -44 then b
      else panel false false false j) := by
  by_cases l : j< -44
  · simp [panel,row,install,l,show j≠ -41 by omega,show j≠ -43 by omega,show j≠ -44 by omega]
  by_cases w : 0<j
  · have h (i a b : Bool) : panel i a b j=false :=
      (program (wire i) (data i a b)).2.1 _ w
    simp [h,show j≠ -41 by omega,show j≠ -43 by omega,show j≠ -44 by omega]
  unfold panel row install
  rw [if_neg l,if_neg l,cellWord i a b ⟨(j- -44).toNat,by omega⟩]
  simp only [show (j- -44).toNat=3 ↔ j= -41 by omega,
    show (j- -44).toNat=1 ↔ j= -43 by omega,show (j- -44).toNat=0 ↔ j= -44 by omega]

theorem logic (i a b s : Bool) :
    applyBit (data i a b) (applyBit (wire i) s)=
      (!b ^^ ((s == i) && (a ^^ i))) := by decide +revert +kernel

theorem guardCheck :
    let q := walk 0x10000ef41064 991
    let h := walk q 8192
    q.testBit 4=false ∧ h.testBit 4=true ∧ (hop h).testBit 4=false := by
  set_option maxRecDepth 50000 in decide +kernel

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay.Dual
