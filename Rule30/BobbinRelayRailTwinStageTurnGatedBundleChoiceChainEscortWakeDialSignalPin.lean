import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialSignalPad

/-!
The physical output trajectory starts at site 12182 on every input. The clock probes launch from the translated patch boundary.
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

variable {M : Machine} {G i : Nat}

def signal (x : Row) (t : Nat) := Rule30.run x t (12182+↑t)

def Resets (x : Row) (G d s k : Nat) (p b : Point) :=
  Visit (slide x (-↑s)) G d k p ∧ knocks (slide x (-↑s)) G d p b

def Tells (x : Row) (G d s : Nat) :=
  ∃k p b,Resets x G d s k p b ∧ signal x b.1=false

theorem origin (M : Machine) (G i : Nat) :
    slide (normalized M G i) (-↑(distance G M.d i))=sheet M G i := by
  funext z
  rw [slide,normalized,slide,show z+ -↑(distance G M.d i)+↑(distance G M.d i)=z by omega]

theorem physical (M : Machine) (G i t : Nat) :
    signal (normalized M G i) t=ray (sheet M G i) (place (units G M.d i)-4) t := by
  rw [signal,normalized,moved,ray]
  exact congrArg (Rule30.run _ _) (by unfold place distance;omega)

theorem report (M : Machine) (G i : Nat) :
    Tells (normalized M G i) G M.d (distance G M.d i) ↔
      Report (sheet M G i) G M.d (place (units G M.d i)) := by
  simp only [Tells,Report,Resets,origin,physical,and_assoc]

theorem headAt (h : Room M G) (z : Aligned M G i) (l : M.d%8=4) :
    let k := units G M.d i
    let u := epoch k (M.d*i)
    Header (sheet M G i) (place k) u ∧ u%8=7 := by
  refine ⟨literal M G (enough h i),initialPhase (enough h i) ?_ ?_⟩
  · rw [Nat.mul_mod,l]
    have := z.2.1
    omega
  rw [units,Nat.mul_mod,z.2.1,Nat.mul_zero,Nat.zero_mod]

end Signal

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
