import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockStock

/-!
The counter has settled at tick 100. Five ticks restore the western prefix and the two incoming lanes.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option exponentiation.threshold 1024
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

private def truth (a b c d : Bool) : Op :=
  fun x y => if x then if y then d else c else if y then b else a

private theorem chart : ∀a b c d w,
    let f := truth a b c d
    let z := control f w
    (sweep z 100)%2^416=(sweep z 105)%2^416 ∧
    (∀i : Fin 5,command z (100+i.val)=clock i.val) ∧
    (∀i : Fin 10,command z i.val=loadFeed (encode f w) i.val) ∧
    ∀v,deliver (initial v (encode f w)) (fun i => command z (10+i)) 90=record v (f v w) := by
  decide +kernel

theorem certificate (f : Op) (w : Bool) :
    let z := control f w
    (sweep z 100)%2^416=(sweep z 105)%2^416 ∧
    (∀i : Fin 5,command z (100+i.val)=clock i.val) ∧
    (∀i : Fin 10,command z i.val=loadFeed (encode f w) i.val) ∧
    ∀v,deliver (initial v (encode f w)) (fun i => command z (10+i)) 90=record v (f v w) := by
  have a : truth (f false false) (f false true) (f true false) (f true true)=f := by
    funext x y
    cases x <;> cases y <;> rfl
  have t := chart (f false false) (f false true) (f true false) (f true true) w
  rw [a] at t
  exact t

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
