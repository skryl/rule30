import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionLink

/-!
When the generated selector is low, the carry and sum of a half-adder use the very same physical route three ticks apart.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Fourth

def short := 575408

def Transmission (x : Row) (t : Nat) (r : Bool) :=
  let s := t+short
  let a := Carrier.ray x s 1152527
  Carrier.ray x t 1709=r ∧ Carrier.ray x s 1152525=r ∧ Carrier.ray x s 1152526=false ∧
    Act (Carrier.ray x (s+1)) 1152527 (a ^^ r) ∧
    Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail.mask (Carrier.ray x t) 1709 short=false ∧
    Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail.through x 1709 1152527 t short a false

variable {x : Row} {t : Nat} {d e r : Bool}

private theorem reads : ∀d e : Bool,
    let b := EpochFork.exactBand EpochFork.Bank.width (EpochFork.Bank.word false d e)
    let a := EpochFork.motion b 2
    let z := EpochFork.motion b 5
    a.mask.testBit 1709=true ∧ a.bits.testBit 1709=(d && e) ∧
      z.mask.testBit 1709=true ∧ z.bits.testBit 1709=(d ^^ e) := by
  decide +kernel

theorem sourceBits (q : Joint x false d e) :
    Carrier.ray x 2 1709=(d && e) ∧ Carrier.ray x 5 1709=(d ^^ e) := by
  obtain ⟨a,b,c,r⟩ := reads d e
  exact ⟨((q.1.initial.go 2).known 1709 a).trans b,((q.1.initial.go 5).known 1709 c).trans r⟩

theorem unchanged (q : Joint x false d e)
    (a : Carrier.ray x t 1709=r) (p : drive false d e (t+short)=r) :
    Transmission x t r := by
  let s := t+short
  let old := Carrier.ray x s 1152527
  have b : Carrier.ray x s 1152525=r := (q.2.2 _).trans p
  have g : Carrier.ray x s 1152526=false := q.2.1.guard s
  have h : Carrier.ray x (s+1) 1152527=(old ^^ r) := by
    have u : Carrier.ray x (s+1) 1152527=(old ^^ Carrier.ray x s 1152525) := q.2.1.write s
    rw [u,b]
  have y := Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail.transfer (i:=1709) (j:=1152527) (x:=x)
    (u:=t) (d:=short) (r:=old) (q:=r) (sign:=false) (by decide) a g rfl
    (by rw [Bool.xor_false];exact b)
  have z : Rule30.Transit.Wake.Armed (Carrier.ray x (s+1)) 24 1152527 :=
    q.2.1.later (s+1)
  exact ⟨a,b,g,action z h,y⟩

theorem halfAdder (q : Joint x false d e) :
    Transmission x 2 (d && e) ∧ Transmission x 5 (d ^^ e) := by
  obtain ⟨a,b⟩ := sourceBits q
  exact ⟨unchanged q a (by cases d <;> cases e <;> decide),
    unchanged q b (by cases d <;> cases e <;> decide)⟩

end Fourth

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
