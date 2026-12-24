import Rule30.CouplerStripeSelectBankVoteEastResult
import Rule30.QueueDialRollSound

/-! The kernel verifies each temporal column including
its cyclic wrap. The input word and the two returned frames
cover moving offsets −19 through 34. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Dial

def row (b : Bool) := encode [false,b]
def date := 262144
def code (b : Bool) := if b then 0x36f169e9d80000 else 0x26f169e9d80000
def send (b : Bool) := if b then 0x36f169e9d80013 else 0x26f169e9d80011
def recv (b : Bool) := if b then 0x36f169e9d80003 else 0x26f169e9d8000c

def span (b : Bool) := if b then date+date else date+date+(date+date)
def reset (b : Bool) := if b then 0x36f169e9d80003 else 0x26f169e9d80002

theorem table (b : Bool) : Roll.check (code b) 54 54=true ∧
    (∀i : Fin 54,Roll.atTime (code b) 54 date i.val=(send b).testBit i.val) ∧
    (∀i : Fin 54,Roll.atTime (code b) 54 (date+date) i.val=(recv b).testBit i.val) ∧
    (∀i : Fin 54,Roll.atTime (code b) 54 (span b) i.val=(reset b).testBit i.val) ∧
    Roll.atTime (code b) 54 (span b+(date+date)) 0=false ∧
    Roll.atTime (code b) 54 (span b+span b) 0=false := by
  cases b <;> decide +kernel

end Rule30.WriteChain.Select.Bank.Vote.East.Bit
