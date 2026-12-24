import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineRestore

/-!
The command, adjustment and fee searches are serial. One probe can
perform all three, including all earlier failed samples, in order.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Spine
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)

open Junction (slot reach)

theorem forwardSteps (G z w a : Nat) :
    Junction.link (Balanced.wire G none) (Balanced.wire G (some 1)) ∧
    Junction.link (Balanced.wire G (some a)) (Balanced.wire G (some (a+1))) ∧
    Junction.link (reach G z) (reach G (z+1)) ∧
    Junction.link (slot G z (w+1)) (slot G z (w+2)) := by
  dsimp only [Junction.link,Junction.hop,Balanced.wire,reach,slot,Junction.outlet,
    Junction.encode,Flow.Paths.join,localStep]
  refine ⟨⟨by omega,?_⟩,⟨by omega,?_⟩,⟨by omega,?_⟩,⟨by omega,?_⟩⟩ <;>
    apply Prod.ext <;> dsimp <;> omega

theorem turns {G a z w c : Nat} (g : 2≤G) (r : a<G) (u : 0<z) (v : z≤G) (y : w<G) (b : 0<c) :
    localStep (Balanced.wire G none) ∧ Junction.link (Balanced.wire G (some a)) (reach G 1) ∧
    Junction.link (reach G z) (slot G z 1) ∧ Junction.link (slot G z w) (beam G c) := by
  exact ⟨(Junction.toReach (show bounded G none from Nat.zero_lt_of_lt r) u v).1,
    (Junction.toReach (show bounded G (some a) from r) (show 0<1 by decide) (show 1≤G by omega)).2,
    Junction.toSlot u v (show 1<G by omega),Junction.toLaunch b u v y _⟩

end Spine

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
