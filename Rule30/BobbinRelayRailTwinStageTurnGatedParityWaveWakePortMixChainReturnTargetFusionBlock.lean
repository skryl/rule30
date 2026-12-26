import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionMenu
import Rule30.TideCheckpoint

/-!
The elaborator only proposes intermediate natural numbers. Every cycle and the relation between the endpoints are checked by the kernel.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Menu
open Lean Meta Elab
open Rule30.TideKernel.Checkpoint (num bool proved)

private def compare (h : Nat) (u v : Bool) : TermElabM Expr := do
  let k := code h
  let e := h.testBit (Packed.index u v)
  let a := pattern (expanded u v) k 44
  let key := `Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion.Menu.Probes
  let tag := Name.num key (4*h+Packed.index u v)
  let mut w := a
  let mut i := 0
  let mut p ← mkEqRefl (num a)
  while i < cycles u do
    let n := min 240 (cycles u-i)
    let j := i+n
    let z := cycleN w n
    let step := mkApp2 (mkConst ``cycleN) (num w) (num n)
    let next ← proved (.num (tag ++ `piece) j) step (num z) (← mkEqRefl (num z))
    let whole := mkApp2 (mkConst ``cycleN) (num a) (num j)
    let proof := mkAppN (mkConst ``link)
      #[num a,num w,num z,num i,num n,num j,p,next,← mkEqRefl (num j)]
    p ← proved (.num (tag ++ `through) j) whole (num z) proof
    i := j
    w := z
  return mkAppN (mkConst ``close)
    #[num k,bool u,bool v,bool e,num a,num w,← mkEqRefl (num a),p,← mkEqRefl (num (w%2^(span u)))]

def proveCase (i : Nat) : TermElabM Unit := do
  let pf := mkAppN (mkConst ``row) #[num i,← compare i false false,← compare i false true,
    ← compare i true false,← compare i true true]
  let key := `Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion.Menu
  addDecl (.thmDecl {
    name := key ++ Name.mkSimple ("case" ++ toString i)
    levelParams := []
    type := mkApp (mkConst ``RowOk) (num i)
    value := pf
  })

end Menu

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
