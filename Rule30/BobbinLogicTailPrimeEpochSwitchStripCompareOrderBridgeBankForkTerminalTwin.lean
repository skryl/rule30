import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalExtension

/-! The earlier pair of passive guards. A bit at ray 58287
selects 87867 or 229338 as the next period-doubling register.
The same strip certificate checks both continuations. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
open Lean Elab

def wallPath (high : Bool) : List UInt16 :=
  [0xffff,0xaaaa,0xcccc,0xd2d2,0x27d8,0x8c20,if high then 0x1296 else 0xed69]

elab "twin_candidate% " op:num : term => do
  let bits := Search.propose (wallPath (op.getNat != 0)) 4
  let rec chunks (v : Nat) : Nat → Expr
    | 0 => mkRawNatLit v
    | n+1 =>
      let shift := v.log2/2
      mkApp3 (mkConst ``Search.join) (chunks (v%(1<<<shift)) n) (chunks (v>>>shift) n)
        (mkRawNatLit shift)
  return chunks bits 6

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
