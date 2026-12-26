import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionCache

/-!
The selector is the generated low digit and the value at the selected address is the independently computed high digit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem assembled {m0 m1 m2 m3 : Mask} {a b : Bool}
    (r : march m0 three 39=m1) (s : march m1 three 39=m2)
    (g : march m2 three 39=m3) (f : Verified (march m3 three 39) a b) :
    Verified (march m0 three 156) a b := by
  rw [show 156=3*13+117 by rfl,slice m0 13 117,r,show 117=3*13+78 by rfl,
    slice m1 13 78,s,show 78=3*13+39 by rfl,slice m2 13 39,g]
  exact f

theorem install {m0 : Mask} {a b : Bool} {n code : Nat}
    (p : march (front a b) (translate code) n=m0)
    (v : Verified (march m0 three 156) a b) :
    Verified (arrive a b code n) a b := by
  unfold arrive
  rw [front_ok,p]
  exact v

/-- Incoming pairs 210233200, with the earliest pair in the two least significant bits. -/
theorem direct : Routes 12166 9 (fun u _ => u) (fun _ v => v) :=
  fun u v => install (a:=u) (b:=v) (n:=9) (code:=12166) (m0:=start0 u v) (ready u v)
    (assembled (m0:=start0 u v) (m1:=start1 u v) (m2:=start2 u v) (m3:=start3 u v)
      (a:=u) (b:=v) (tick1 u v) (tick2 u v) (tick3 u v) (finish u v))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
