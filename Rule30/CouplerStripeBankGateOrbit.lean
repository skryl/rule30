import Rule30.CouplerStripeBankForkOrbit

/-! Six further orbits. The other two were checked for routing with the third pin fixed high. -/
namespace Rule30.WriteChain.Bank.Gate
open Lean Elab
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

set_option maxRecDepth 64000
set_option maxHeartbeats 4200000000

def code (q r s : Bool) : Nat :=
  0x42fd60f56377f6daf2ecc4c022a0a2 + 2^29*q.toNat + 2^117*r.toNat + 2^121*s.toNat

def tag : Bool → Bool → Bool → Name
  | false,false,true => `Rule30.WriteChain.Bank.ForkCheck.zero
  | false,true,true => `Rule30.WriteChain.Bank.ForkCheck.one
  | false,false,false => `Rule30.WriteChain.Bank.Gate.noneSet
  | false,true,false => `Rule30.WriteChain.Bank.Gate.middle
  | true,false,false => `Rule30.WriteChain.Bank.Gate.first
  | true,false,true => `Rule30.WriteChain.Bank.Gate.outside
  | true,true,false => `Rule30.WriteChain.Bank.Gate.leading
  | true,true,true => `Rule30.WriteChain.Bank.Gate.allSet

run_elab
  for q in [false,true] do
    for r in [false,true] do
      for s in [false,true] do
        if q || !s then
          discard <| ForkCheck.generate (tag q r s) (code q r s)

end Rule30.WriteChain.Bank.Gate
