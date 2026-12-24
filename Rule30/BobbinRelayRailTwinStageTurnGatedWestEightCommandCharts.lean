import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandCode

/-!
The low eight cells of the next controller ignore all eastern input. The contact evaluates the selected gate.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem clearing : ∀m : Fin 5,∀u : Bool,∀n : Fin 6,∀v : Fin 128,
    evolve (join 1 17 (patch ⟨m,u⟩ n) v.val) 8%256=state n := by
  decide +kernel

theorem chart : ∀m : Fin 5,∀u : Bool,∀v : Fin 256,
    (transfer ⟨m,u⟩ v.val).testBit 0=call ⟨m,u⟩ v.val := by
  decide +kernel

theorem forceCommand (b : Bool) (v : Nat) : call ⟨0,b⟩ v=b := by
  simp [call,key]

def weight : Nat → Nat
  | 0 => 0
  | n+1 => weight n + (call ⟨3,false⟩ n).toNat

theorem full : weight 256=197 := by decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
