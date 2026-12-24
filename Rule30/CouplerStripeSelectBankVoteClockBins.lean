import Rule30.CouplerStripeSelectBankVoteResult

/-! Two sets of low bits on the 38-cell window.
At the 1024-tick returns of the slow parameter's eastern
suffix, these sets exchange. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Clock
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
def tail (r : Bool) : Nat := if r then 0xde2d3d3 else 0xde0d3d3

def mask (odd : Bool) : Nat := if odd then
  0x606060a00ff0000000000000000000000909090a00000000f0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056959a95000000006a656aa60000000000000000
else
  0x95959a59000000000000000000000000a656a66500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00f00000000a060606000000000909005090ff0000000000000

def Member (odd : Bool) (v : Nat) : Prop :=
  v >>> 10=tail false ∧ (mask odd).testBit (v%1024)=true

def wide (p q r : Bool) : Nat := word true p q r <<< 6

theorem init (p q : Bool) : Member false (wide p q false) := by
  unfold Member
  decide +revert +kernel

theorem separate (k : Fin 1024) :
    (mask true).testBit k.val=true → (mask false).testBit k.val=false := by
  decide +revert +kernel

theorem swap (odd : Bool) (k : Fin 1024) :
    (mask odd).testBit k.val=true →
      Member (!odd) (Select.evolve (1024*tail false+k.val) 1024) := by
  unfold Member
  decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Vote.Clock
