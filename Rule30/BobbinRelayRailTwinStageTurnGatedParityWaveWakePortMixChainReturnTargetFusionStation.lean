import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionLaunch
import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionHierarchy
import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionExterior

/-!
Both initial exterior words and the generated signal on one orbit. The shift is a single translation at initialization.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Station (x : Row) (o d : Int) (t : Nat) (u v c h : Bool) (n : Nat) :=
  Exterior x (t+195+n) ∧
  Loaded x o d t u v c h n ∧
  Registers (frame x o d (t+195+n+156)) c h

variable {x : Row} {o d : Int} {t n k s : Nat} {u v c r : Bool} {f g h : Op}

theorem fixedFrame (x : Row) (o d : Int) (t i : Nat) :
    frame (place x o d t) (o-biasAt o d t) d i=frame x o d i := by
  funext j
  rw [atFrame,placed,atFrame]

theorem fixedLoad (e : Loaded x o d t u v c r n) (s : Nat) :
    Loaded (place x o d s) (o-biasAt o d s) d t u v c r n := by
  unfold Loaded Digits Decoder.Outputs wall
  simp only [placed,fixedFrame]
  exact e

theorem station (p : block x o d t=home u) (q : Fixed x t) (f : Op) (w : Bool)
    (a : Routes k n g h) :
    let s := t+195+n
    let y := place (load x o d t f w k n) o d s
    Station y (o-biasAt o d s) d t u (f u w) (g u (f u w)) (h u (f u w)) n := by
  intro s y
  have r := loaded p f w a
  have j := fixedLoad r s
  refine ⟨exterior r.2.2.1 ?_,j,triggered j.2.2.2⟩
  obtain ⟨m,l⟩ := q.2
  refine ⟨m+(intercept o d t).toNat,?_⟩
  intro i b
  exact ((launch x o d t f w k n).1 i (by omega)).trans (l _ (by omega))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
