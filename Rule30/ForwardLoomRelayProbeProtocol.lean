import Rule30.ForwardLoomRelayProbeTime
import Rule30.CompassQueueFlareProbeProtocol

namespace Rule30.ForwardLoom.RelayAll.Probe
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (program target)

def protocol : ProbePlan.Protocol target where
  pick := pick
  result := result
  earlier w h := by
    obtain ⟨i,l,m,_⟩ := firstBy w h
    have g := timing w i (Nat.le_of_lt l)
    exact ⟨i,m,Nat.lt_trans g.1 g.2⟩

theorem initialized (w : Word) : protocol.simulation.Rel (Relay.start w) (code.row w) :=
  protocol.begins w

theorem launched (w : Word) (i : Nat) (h : Couple.Path target w i) :
    let t := Couple.stamp target w i
    protocol.simulation.Rel (Relay.atStep w i) (run (code.row w) t) ∧
      ∀ j<t,¬Prefix.alarm.fires (run (code.row w) j) :=
  ⟨ProbePlan.Protocol.Rel.launch w i h,protocol.clear h⟩

end Rule30.ForwardLoom.RelayAll.Probe
