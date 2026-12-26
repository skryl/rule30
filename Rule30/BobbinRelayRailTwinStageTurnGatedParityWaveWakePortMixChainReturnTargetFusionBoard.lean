import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionProgram
import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionComb

/-!
An actual computed selector chooses the address of an independently initialized phase in a growing hierarchy.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int} {T n N r u : Nat}

theorem physical (z : Drifted x o T) (l : 1≤N)
    (p : pause N n (address x o T n)≤u) (r : Nat) :
    ∃U,Landing x o T n U ∧ ∃e≤2,∀i<n,∃a b,Write.Opposite b a n i ∧
      ∀c f w,Board (craft x o T n N r (u+e) U c a b f w 12166 9)
        x o T n N r (u+e) U a b f w 9 (fun j _ => j) (fun _ v => v) := by
  obtain ⟨U,q,e,t,y⟩ := selectableBoard z l p r
  refine ⟨U,q,e,t,?_⟩
  intro i j
  obtain ⟨a,b,v,h⟩ := y i j
  exact ⟨a,b,v,fun c f w => h c f w _ _ _ _ direct⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
