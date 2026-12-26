import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionRegister
import Lean.Elab.BuiltinEvalCommand

/-!
A 24-bit column solver proposes one large reference prefix for each generated address. Every property of these integers is separately checked by the kernel.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Fourth
open Lean Elab

def address (c : Bool) : Nat := if c then 5733981 else 1152527

def pulses (c : Bool) : Nat := if c then 0xf282ac else 0xaed85a

private def rot (z n : UInt32) : UInt32 :=
  ((z <<< n) ||| (z >>> (24-n))) &&& 0xffffff

private def east (a b : UInt32) : UInt32 := Id.run do
  let mut v := rot (a ^^^ b) 1
  let mut m := rot ((~~~b) &&& 0xffffff) 1
  for k in [1,2,4,8,16] do
    v := v ^^^ (m &&& rot v k)
    m := m &&& rot m k
  return v

private def propose (c : Bool) : Nat := Id.run do
  let mut out := EpochFork.Bank.word c false false
  let mut a : UInt32 := if c then 3769423 else 9569040
  let mut b : UInt32 := if c then 3767139 else 12718271
  let mut partialWord := 0
  let mut used := 0
  let mut pos := EpochFork.Bank.width
  for _ in [EpochFork.Bank.width:address c] do
    let v := east a b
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

elab "fourth_prefix% " key:num : term => do
  let c := key.getNat == 1
  return parts (propose c) (if c then 11 else 9)

end Fourth

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
