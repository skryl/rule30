import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEastBounds

/-!
Far enough into the same orbit, a finite eastern interval cannot be spatially periodic at any prescribed period.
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

namespace East
open Rule30.TrackFront.Wake (Tile Key mass trim margin)

variable {M : Machine} {x : Row} {G i j : Nat} {a p : Int}

theorem vanish (h : Room M G) (f : Active x M G 0) (s : 0<p) :
    ¬Tile (row x G M.d 0 (wait G M.d a p)) a (border G M.d a p) p := by
  let K := windup G M.d a
  let H := lock G M.d a p
  let V := speed G M.d
  let W := length G M.d
  let T := duration G M.d
  let m := ceiling G M.d a p
  let R := margin m (T*H)
  have l₁ := movement h K
  have l₂ := movement h H
  change T*K+V*K=W*K ∧ K≤W*K at l₁
  change T*H+V*H=W*H ∧ H≤W*H at l₂
  have y : m≤↑H := by unfold H lock m;omega
  have e := enough h a
  change a-↑(W*K)≤408-↑(2*W:Nat)-53 at e
  intro r
  rw [wait,shift] at r
  let v := row x G M.d 0 H
  have q := shiftTile (x:=v) h K r
  have z : Tile (Rule30.run v (T*K)) (a-↑(V*K))
      ((408+R+↑(V*H))+Rule30.TrackFront.Wake.trim p (T*K)) p := by
    intro i l g
    apply q _ l
    change i≤408+R+↑(W*(H+K):Nat)+Rule30.TrackFront.Wake.trim p (T*K)-↑(V*K)
    rw [Nat.mul_add W]
    omega
  obtain ⟨b,c,g,u⟩ := Rule30.TrackFront.Wake.lift s (Int.le_refl _) z
  change b≤m at g
  have w := shiftTile h H u
  rw [show (408+R+↑(V*H:Nat))-↑(V*H:Nat)=408+R by omega] at w
  have t := regress (k:=H) (m:=m) h f c g (Nat.le_refl (T*H)) (by omega) w
  apply breaks h f c _ t
  change a-↑(V*K)-↑(T*K)-↑(V*H)-↑(T*H)≤408-b-↑W
  dsimp only [W,V,H,K,T,m] at l₁ l₂ y e g ⊢
  omega

theorem missing (h : Room M G) (f : Active x M G i) (s : 0<p)
    (l : wait G M.d a p≤j) :
    ¬Tile (row x G M.d i j) a (border G M.d a p) p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm,shift]
  exact vanish h (present h f _) s

end East

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
