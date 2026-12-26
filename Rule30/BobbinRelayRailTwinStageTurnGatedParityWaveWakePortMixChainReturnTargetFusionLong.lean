import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionRegister
import Lean.Elab.BuiltinEvalCommand

/-!
A 40-tick proposal through both possible fourth-register locations before the command.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Long
open Lean Elab

def size := 5733976
def guardBit := 842375

private def rot (z n : UInt64) : UInt64 :=
  ((z <<< n) ||| (z >>> (40-n))) &&& 0xffffffffff

private def east (a b : UInt64) : UInt64 := Id.run do
  let mut v := rot (a ^^^ b) 1
  let mut m := rot ((~~~b) &&& 0xffffffffff) 1
  for k in [1,2,4,8,16,32] do
    v := v ^^^ (m &&& rot v k)
    m := m &&& rot m k
  return v

private def propose (seed : Nat) : Nat := Id.run do
  let mut out := seed
  let mut a : UInt64 := 990226 * 1048577
  let mut b : UInt64 := 789560 * 1048577
  let mut partialWord := 0
  let mut used := 0
  let mut pos := width
  for j in [width:size] do
    let v := if j == guardBit then 84282361350 else east a b
    partialWord := partialWord ||| (((v &&& 1).toNat) <<< used)
    used := used + 1
    if used == 512 then
      out := out ||| (partialWord <<< pos)
      pos := pos + used
      used := 0
      partialWord := 0
    a := b
    b := v
  return out ||| (partialWord <<< pos)

@[noinline] def merge (lo hi n : Nat) := lo ||| (hi <<< n)

private def parts (v : Nat) : Nat → Expr
  | 0 => mkRawNatLit v
  | n+1 =>
    let shift := v.log2 / 2
    mkApp3 (mkConst ``merge) (parts (v % (1 <<< shift)) n) (parts (v >>> shift) n) (mkRawNatLit shift)

elab "long_prefix% " key:num : term => do
  return parts (propose (expanded false false + key.getNat)) 11

end Long

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
