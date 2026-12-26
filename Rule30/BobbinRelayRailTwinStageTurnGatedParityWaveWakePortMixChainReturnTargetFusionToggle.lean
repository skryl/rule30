import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionReturn
import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionExecution

/-!
Waiting five periods of the first three digits complements only the fourth digit. Comparing both launches uses equality of the entire precharged extent, not an external choice of that digit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Fourth
variable {x y : Row} {u v c d e : Bool} {o a : Int} {t m k : Nat}

def settleAt := EpochFork.Bank.delay+(gap+48)
def mark (t m : Nat) := epoch t m+settleAt

theorem opposite (q : Joint x c d e) :
    Carrier.ray x 120 (↑(address c))=(!x (↑(address c))) := by
  have p : ∀a b h f : Bool,carry a b h f 120=(!f) := by decide +kernel
  rw [trace q,p]

theorem entry (p : Installed x o a t u v c d k m) (r : Reaches k u v c d e) :
    EpochFork.Holds (Carrier.ray (frame x o a (epoch t m)) EpochFork.Bank.delay)
      EpochFork.Bank.width (EpochFork.Bank.word c d (!e)) := by
  obtain ⟨b,h⟩ := EpochFork.Bank.ready p.2.2.2.2.2
  have z : b=(!e) := (EpochFork.Bank.carry h).2.1.symm.trans (dateValue p r)
  rw [←z]
  exact h

theorem both (p : Installed x o a t u v c d k m) (r : Reaches k u v c d e) :
    Joint (frame x o a (mark t m)) c d (!e) ∧
    Joint (frame x o a (mark t (m+6))) c d (!e) := by
  have q := entry p r
  have b := every q 20
  rw [show EpochFork.Bank.count d (!e) 20=(d,!e) by cases d <;> cases e <;> rfl] at b
  rw [mark,mark,show epoch t (m+6)+settleAt=epoch t m+(EpochFork.Bank.delay+(gap+48+6*20))
    by unfold epoch onset settleAt;omega,settleAt,later,later,
    Carrier.add _ EpochFork.Bank.delay (gap+48),Carrier.add _ EpochFork.Bank.delay (gap+48+6*20)]
  exact ⟨joint q,b⟩

theorem toggle (p : Installed x o a t u v c d k m) (r : Reaches k u v c d e)
    (h : Carrier.Agree 5733981 (frame x o a (epoch t m)) (frame y o a (epoch t (m+6)))) :
    frame x o a (mark t (m+6)) (↑(address c))=(!frame y o a (mark t (m+6)) (↑(address c))) := by
  have z := opposite (both p r).1
  have g := h.after settleAt (↑(address c)) (by cases c <;> decide)
  rw [←later,←later] at g
  rw [←later,show mark t m+120=mark t (m+6) by unfold mark epoch onset;omega] at z
  rw [z]
  exact congrArg Bool.not g

end Fourth

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
