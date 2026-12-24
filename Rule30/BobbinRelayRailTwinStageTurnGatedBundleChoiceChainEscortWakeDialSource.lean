import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialTurn

/-!
At consecutive genuine turns, j same-site comparisons between two sets of raw bits test divisibility of the successor by 2^j. A fixed delay gives any proposed residue.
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

variable {M : Machine} {G i k n : Nat} {p q b c : Point}

def delayed (M : Machine) (G i r m : Nat) (b c : Point) :=
  packet (bankAt M G i) r c.1=packet (bankAt M G i) r (b.1+spacing G M.d*m)

theorem source (h : Room M G) (g : Growing M) (v : 2≤G)
    (r : Visit (Spine.rowAt M G i) G M.d k p) (s : Visit (Spine.rowAt M G i) G M.d (k+1) q)
    (u : knocks (Spine.rowAt M G i) G M.d p b)
    (w : knocks (Spine.rowAt M G i) G M.d q c) (j m : Nat) :
    delayed M G i j m b c ↔ iterateSource M.next i (k+1)%2^j=m%2^j := by
  have f : repeatable (Spine.rowAt M G i) M G i := Balanced.loadedRow ..
  rw [delayed,dates h g v f r s u w,compare (installed h i)]

theorem direct (h : Room M G) (g : Growing M) (v : 2≤G)
    (r : Visit (Spine.rowAt M G i) G M.d k p) (s : Visit (Spine.rowAt M G i) G M.d (k+1) q)
    (u : knocks (Spine.rowAt M G i) G M.d p b)
    (w : knocks (Spine.rowAt M G i) G M.d q c) (j : Nat) :
    packet (bankAt M G i) j c.1=packet (bankAt M G i) j b.1 ↔
      2^j ∣ iterateSource M.next i (k+1) := by
  have f : repeatable (Spine.rowAt M G i) M G i := Balanced.loadedRow ..
  rw [dates h g v f r s u w,measures (installed h i)]

theorem parity (h : Room M G) (g : Growing M) (v : 2≤G)
    (r : Visit (Spine.rowAt M G i) G M.d k p) (s : Visit (Spine.rowAt M G i) G M.d (k+1) q)
    (u : knocks (Spine.rowAt M G i) G M.d p b)
    (w : knocks (Spine.rowAt M G i) G M.d q c) :
    bankAt M G i 0 c.1=bankAt M G i 0 b.1 ↔ iterateSource M.next i (k+1)%2=0 := by
  have f : repeatable (Spine.rowAt M G i) M G i := Balanced.loadedRow ..
  rw [dates h g v f r s u w]
  simpa only [Nat.pow_zero,Nat.one_mul] using
    topBit (installed h i) 0 b.1 (iterateSource M.next i (k+1))

theorem option (h : Room M G) (g : Growing M) (v : 2≤G)
    (r : Visit (Spine.rowAt M G i) G M.d k p)
    (u : knocks (Spine.rowAt M G i) G M.d p b)
    (y : q=Flow.Paths.join p (guide G M.d (iterateSource M.next i k) (M.d*n)))
    (w : knocks (Spine.rowAt M G i) G M.d q c) (j m : Nat) :
    delayed M G i j m b c ↔ n%2^j=m%2^j := by
  have f : repeatable (Spine.rowAt M G i) M G i := Balanced.loadedRow ..
  rw [delayed,rivals h g v f r u y w,compare (installed h i)]

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
