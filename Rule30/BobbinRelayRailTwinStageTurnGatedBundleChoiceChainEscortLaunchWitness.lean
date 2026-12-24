import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunch

/-!
Fifteen literal selector and bridge differences align the phases to allow fixed-site observation.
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

def holes : Fin 15 → Nat := fun k =>
  [3,17,31,15,14,28,57,56,130,54,23,7,6,65,19][k.val]!

def tag (D : Nat) := holes ⟨D%15,by omega⟩
def wait (D : Nat) := D+tag D-3
def headBit (x : Row) (D : Nat) := Rule30.run x (wait D) 408

theorem lookup (D : Nat) :
    3≤tag D ∧ tag D≤130 ∧ wait D%15=0 ∧
    bridge (tag D)=false ∧ Twin.selector (tag D)=true := by
  have w : ∀k : Fin 15,3≤holes k ∧ holes k≤130 ∧ (k.val+holes k-3)%15=0 ∧
    bridge (holes k)=false ∧ Twin.selector (holes k)=true := by decide +kernel
  obtain ⟨a,b,c,e,f⟩ := w ⟨D%15,by omega⟩
  refine ⟨a,b,?_,e,f⟩
  unfold wait tag
  dsimp only at c
  omega

theorem initial (x : Row) : headBit x 0=x 408 := rfl

theorem ordered {a b : Nat} (h : a+127<b) : wait a<wait b := by
  have y := lookup a
  have z := lookup b
  unfold wait
  omega

theorem duration (D : Nat) : D≤wait D ∧ wait D≤D+127 ∧ 15*(wait D/15)=wait D := by
  have y := lookup D
  obtain ⟨l,g,w,_⟩ := y
  unfold wait at *
  omega

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
