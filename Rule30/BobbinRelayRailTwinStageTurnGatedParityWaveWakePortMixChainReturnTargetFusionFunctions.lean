import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionChoices

/-!
One arithmetic launch, independent physical functions for the address and payload, then recurring operations without a time bound.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int} {T n N r u : Nat}

theorem functions (z : Drifted x o T) (l : 1≤N)
    (p : pause N n (address x o T n)≤u) (r : Nat) :
    ∃U,Landing x o T n U ∧ ∃e≤2,∀i<n,∃a b,Write.Opposite b a n i ∧
      ∀c f w g h,Board (craft x o T n N r (u+e) U c a b f w (Packed.script g h) 44)
        x o T n N r (u+e) U a b f w 44 g h := by
  obtain ⟨U,q,e,t,y⟩ := selectableBoard z l p r
  refine ⟨U,q,e,t,?_⟩
  intro i j
  obtain ⟨a,b,v,h⟩ := y i j
  exact ⟨a,b,v,fun c f w g d => h c f w _ _ g d (Packed.choices g d)⟩

theorem independent (z : Drifted x o T) (l : 1≤N)
    (p : pause N n (address x o T n)≤u) (r : Nat) :
    ∃U,Landing x o T n U ∧ ∃e≤2,∀i<n,∃a b,Write.Opposite b a n i ∧
      ∀c w g h,Board (craft x o T n N r (u+e) U c a b (fun _ y => y) w (Packed.script g h) 44)
        x o T n N r (u+e) U a b (fun _ y => y) w 44 g h := by
  obtain ⟨U,q,e,t,y⟩ := functions z l p r
  refine ⟨U,q,e,t,?_⟩
  intro i j
  obtain ⟨a,b,v,h⟩ := y i j
  exact ⟨a,b,v,fun c w g d => h c (fun _ y => y) w g d⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
