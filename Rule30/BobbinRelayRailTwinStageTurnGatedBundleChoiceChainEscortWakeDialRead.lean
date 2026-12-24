import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialTable

/-!
The codebook is fixed before the run. It needs just the two j-bit packets at consecutive turns to test a proposed residue.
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

variable {M : Machine} {x : Row} {G i k : Nat} {p q b c : Point}

theorem phase (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p) :
    ∃a,(start M G i k p).1=(check G M.d i).1+spacing G M.d*a := by
  induction r with
  | first => exact ⟨0,by simp [start,bell,Flow.Paths.join,iterateSource]⟩
  | @next k p u r y t ih =>
    obtain ⟨a,e⟩ := ih
    refine ⟨a+iterateSource M.next i (k+1),?_⟩
    rw [consecutive h g v f r (Visit.next r y t),Flow.Paths.join,e,step,Nat.mul_add,Nat.add_assoc]

def codebook (M : Machine) (G i r m : Nat) :=
  entry (bankAt M G i) (spacing G M.d) r (check G M.d i).1 m

theorem read (h : Room M G) (g : Growing M) (v : 2≤G)
    (r : Visit (Spine.rowAt M G i) G M.d k p) (s : Visit (Spine.rowAt M G i) G M.d (k+1) q)
    (u : knocks (Spine.rowAt M G i) G M.d p b)
    (w : knocks (Spine.rowAt M G i) G M.d q c) (j m : Nat) :
    codebook M G i j m (packet (bankAt M G i) j b.1) (packet (bankAt M G i) j c.1) ↔
      m%2^j=iterateSource M.next i (k+1)%2^j := by
  have f : repeatable (Spine.rowAt M G i) M G i := Balanced.loadedRow ..
  obtain ⟨a,z⟩ := phase h g v f r
  rw [(only h g v f r).mp u] at z
  rw [codebook,dates h g v f r s u w,z,decode (installed h i)]

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
