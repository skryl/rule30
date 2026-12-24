import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialSignalPin

/-!
A precise limitation accompanies the synchronized result. The raw pin alone follows the same eight-phase trace for every input.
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

namespace Signal
open Two.Ray (Table Label)

variable {M : Machine} {G i k : Nat} {p b : Point}

theorem pin (h : Room M G) (g : Growing M) (v : 2≤G)
    (z : Aligned M G i) (l : M.d%8=4)
    (r : Resets (normalized M G i) G M.d (distance G M.d i) k p b) :
    signal (normalized M G i) b.1=false ↔ M.done (iterateSource M.next i k) := by
  obtain ⟨a,w⟩ := headAt h z l
  rw [Resets,origin] at r
  rw [physical]
  exact observes h g v (loadedRow h i) z a w r.1 r.2

theorem criterion (h : Room M G) (g : Growing M) (v : 2≤G)
    (z : Aligned M G i) (l : M.d%8=4) :
    Tells (normalized M G i) G M.d (distance G M.d i) ↔ Halts M.next M.done i := by
  obtain ⟨a,w⟩ := headAt h z l
  rw [report]
  exact sound h g v (loadedRow h i) z a w

theorem independent (h : Room M G) (z : Aligned M G i) (l : M.d%8=4) (t : Nat) :
    signal (normalized M G i) t=fourth (7+t) := by
  obtain ⟨a,w⟩ := headAt h z l
  rw [physical,(clock a _).2,fourth,fourth,Nat.add_mod (epoch ..),w,Nat.add_mod 7 t]

theorem stray (h : Room M G) (z : Aligned M G i) (l : M.d%8=4) (n : Nat) :
    ∃t>n,signal (normalized M G i) t=false := by
  obtain ⟨a,w⟩ := headAt h z l
  obtain ⟨t,r,y⟩ := unguarded a w n
  exact ⟨t,r,(physical ..).trans y⟩

end Signal

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
