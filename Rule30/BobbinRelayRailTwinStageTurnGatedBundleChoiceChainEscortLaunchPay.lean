import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchDirect

/-!
Read the weight and payment on the same stationary pin in disjoint fixed intervals.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Launch

variable {M : Machine} {x : Row} {G i j : Nat}

theorem pulseWeight (h : Room M G) (f : Live x M G i) (m : j≤Balanced.weight M i) :
    weight x G j=(j != Balanced.weight M i) := by
  have l := (h.2 i).2.1
  have g := Balanced.positive h
  let D := 45279*G+1687*j
  obtain ⟨q,_,y⟩ := Catch.arm h i
  have a := block (j:=j) _ _ D y m
  rw [q] at a
  have p : wait D≤horizon G := by
    have := (duration D).2.1
    unfold D horizon at *
    omega
  change headBit x D=_
  rw [sample h f p,show 8698+D+tag D=45279*G+(8698+1687*j+tag D) by unfold D;omega,
    ←Nat.add_assoc,a]

theorem pulsePayment (h : Room M G) (f : Live x M G i) (m : j≤payment M i) :
    pay x G j=(j==payment M i) := by
  have l := (h.2 i).2.2
  have b := Balanced.paid h (Balanced.complete h i)
  have a : Flow.distance (bank M G) (Balanced.arm G i 2)=
      Flow.distance (bank M G) (Balanced.base G i)+90558*G := by
    rw [(Tag.Return.motion ..).2,(Tag.Return.motion ..).2,b.2.2,(Balanced.complete h i).2.2,
      Balanced.arm]
    omega
  have p := (duration (90558*G+21796*j)).2.1
  exact direct h f b (Balanced.paySlot h i) l m a (by unfold horizon;omega)

theorem window (h : Room M G) :
    wait (21796*G)<wait (45279*G) ∧ wait (45279*G+1687*G)<wait (90558*G) ∧
    wait (90558*G+21796*G)≤horizon G := by
  have u := Balanced.positive h
  have a := (duration (90558*G+21796*G)).2.1
  exact ⟨ordered (by omega),ordered (by omega),by unfold horizon;omega⟩

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
