import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalCertificate
import Lean.Elab.BuiltinEvalCommand

/-! Propose three spatial witnesses. A column is a cyclic
16-bit word. A nonzero preceding column forces a unique next
column. At a zero column the finite itinerary specifies which
outlet to try. The search output is only a candidate natural
number. The proof checks ordinary Rule 30 evolution separately. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Search
open Lean Elab

private def roll (x k : UInt16) := (x <<< k) ||| (x >>> (16-k))

private def east (x y : UInt16) : UInt16 := Id.run do
  let mut a := roll (x ^^^ y) 1
  let mut m := roll (~~~y) 1
  for k in [1,2,4,8] do
    a := a ^^^ (m &&& roll a k)
    m := m &&& roll m k
  return a

def western : List UInt16 :=
  [0xffff,0xaaaa,0xcccc,0xd2d2,0x27d8,0x73df,0x5393,0x1c43,0xdc37,0xe260,0x294b,0x2568]

def propose (path : List UInt16) (phase : UInt16) : Nat := Id.run do
  let mut out := 0
  let mut packed := 0
  let mut used := 0
  let mut bits := 0
  for first in path do
    let mut a : UInt16 := 0
    let mut b := first
    for _ in [:700000] do
      packed := packed ||| ((((b >>> phase) &&& 1).toNat) <<< used)
      used := used+1
      if used==192 then
        out := out ||| (packed <<< bits)
        bits := bits+used
        packed := 0
        used := 0
      if b==0 then break
      let c := east a b
      a := b
      b := c
  return out ||| (packed <<< bits)

def path (option : Nat) : List UInt16 :=
  western ++ match option with
  | 0 => [0x8b89]
  | 1 => [0x7476,0x39a8]
  | _ => [0x7476,0xc657]

/- Keep the generated C and diagnostic output manageable. The
kernel sees only small literals and exact shifts and unions. -/
@[noinline] def join (lo hi shift : Nat) := lo ||| (hi <<< shift)

private def chunks (v : Nat) : Nat → Expr
  | 0 => mkRawNatLit v
  | n+1 =>
    let shift := v.log2 / 2
    mkApp3 (mkConst ``join) (chunks (v % (1 <<< shift)) n) (chunks (v >>> shift) n)
      (mkRawNatLit shift)

elab "strip_candidate% " op:num : term => do
  let bits := propose (path op.getNat) 1
  return chunks bits 7

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Search
