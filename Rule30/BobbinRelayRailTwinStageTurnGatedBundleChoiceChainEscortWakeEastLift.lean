import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEastPhase

/-!
Once an interval includes western stock, its 010 word prevents any more growth of the pulled-back spatial period.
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

variable {M : Machine} {x : Row} {G k t : Nat} {m p a d e : Int}

theorem keyed (s : 0<p) (h : Tile (Rule30.step x) d (e+p+4) p)
    (y : Key (Rule30.step x) a) (l : d≤a) (b : a≤e) : Tile x (d-1) e p := by
  obtain ⟨j,u,v,z⟩ := Rule30.TrackFront.Wake.ahead s b h l y
  have g := Rule30.TrackFront.Wake.force h (by omega) (by omega) z
  exact fun i r t => Rule30.TrackFront.Wake.expand h g (by omega) i r (by omega)

theorem regress (h : Room M G) (f : Active x M G 0)
    (s : 0<p) (w : p≤m) (l : t≤duration G M.d*k)
    (b : d≤408-↑(2*length G M.d:Nat)-53-↑(speed G M.d*k:Nat))
    (r : Tile (Rule30.run x t) d (408+margin m t) p) :
    Tile x (d-↑t) 408 p := by
  induction t generalizing d with
  | zero => simpa [Rule30.run,margin] using r
  | succ t ih =>
    obtain ⟨a,y,z,g⟩ := witnessAt h f _ l
    rw [Rule30.run] at g
    rw [Rule30.run,margin] at r
    rw [show d-↑(t+1:Nat)=d-1-↑t by omega]
    have u := Rule30.TrackFront.Wake.room (m:=m) (by omega) t
    apply ih (d:=d-1) (by omega) (by omega)
    apply keyed s _ g (by omega) (by omega)
    exact fun i e q => r i e (by omega)

theorem breaks (h : Room M G) (f : Active x M G 0)
    (s : 0<p) (l : d≤408-p-↑(length G M.d)) : ¬Tile x d 408 p := by
  intro w
  have a := w (408-p) (by omega) (by omega)
  have b := w (408-p-↑(length G M.d)) l (by omega)
  rw [show 408-p+p=408 by omega,low h f] at a
  rw [show 408-p-↑(length G M.d)+p=408-↑(length G M.d) by omega,spanEq,
    prior h f,west h f _ (by omega),←a] at b
  contradiction

end East

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
