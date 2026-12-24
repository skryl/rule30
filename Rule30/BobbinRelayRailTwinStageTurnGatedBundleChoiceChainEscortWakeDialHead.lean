import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialFixed

/-!
Every loaded row already has a known five-bit clock at its moving eastern edge. The period is short enough to compute two fixed physical offsets literally.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Dial

def seed : RingScan.Tape := (Stage.head false false).testBit
def startAt (i : Nat) := 13+15*(132*Flow.length i+534-i)

def Header (x : Row) (e : Int) (u : Nat) :=
  (∀z>e,x z=false) ∧ ∀k : Nat,k<5 → x (e-↑k)=RingScan.steps seed u k

theorem seedAt (i k : Nat) (l : k<5) :
    Flow.dataWord i k=RingScan.steps seed (startAt i) k := by
  rw [Flow.dataWord,Reread.source,←RingScan.steps_add]
  exact through (n:=5) (fun t v => if_pos (by omega)) _ k l

theorem header (M : Machine) (G i : Nat) :
    Header (Spine.rowAt M G i) (right (M.d*i)) (startAt (M.d*i)) := by
  refine ⟨Balanced.east M G _,?_⟩
  intro k l
  have a : k<Flow.extent (M.d*i) := by unfold Flow.extent Reread.depthAt;omega
  rw [Spine.rowAt,show right (M.d*i)=↑(Flow.extent (M.d*i)+407:Nat)
    by unfold right Flow.extent Reread.depthAt Turn.last Stage.ray;omega,
    Balanced.literal M G _ _ a,seedAt _ _ l]

theorem rays {x : Row} {e : Int} {u : Nat} (h : Header x e u) (t k : Nat) (l : k<5) :
    ray x (e-↑k) t=RingScan.steps seed (u+t) k := by
  induction t generalizing k with
  | zero => simpa [ray,Rule30.run] using h.2 k l
  | succ t ih =>
    rw [update,←Nat.add_assoc,RingScan.steps]
    match k with
    | 0 =>
      rw [blank h.1 _ (e-↑(0:Nat)+1) (by omega),blank h.1 _ (e-↑(0:Nat)+2) (by omega),ih 0 l,RingScan.push]
      simp [localRule]
    | 1 =>
      rw [show e-↑(1:Nat)+1=e-↑(0:Nat) by omega,blank h.1 _ (e-↑(1:Nat)+2) (by omega),
        ih 1 l,ih 0 (by decide),RingScan.push]
      simp [localRule]
    | j+2 =>
      rw [show e-↑(j+2:Nat)+1=e-↑(j+1:Nat) by omega,
        show e-↑(j+2:Nat)+2=e-↑j by omega,ih _ l,ih _ (by omega),ih _ (by omega),RingScan.push]
      rfl

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
