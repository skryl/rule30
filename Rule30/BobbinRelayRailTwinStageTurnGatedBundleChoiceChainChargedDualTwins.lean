import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualWall

/-!
A control pair. Every queried cell agrees through the terminal low.
The differing bit on the other ray is needed to release the correct
successor, and no single moving wall can match all the observations.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

open Flow.Paths (Point tap)

theorem smallRoom {b : Nat} (l : b<2) : Room (pair b) 4 := ⟨small l, show 2*2≤4 by decide⟩

theorem paired {b : Nat} (l : b<2) :
    opening (twin b) 4 0 ∧ command (twin b) 4 0 2 ∧
      First (fun t => tap (twin b) (probe 4 2 0 0 0 t)) 1 ∧
      tap (twin b) (flag 4 2 0 0 0 1)=(b != 0) := by
  have f : Live (twin b) (pair b) 4 0 := seed ..
  have a : count (pair b) 0=1 ∧ sign (pair b) 0=(b != 0) ∧
      (line (pair b) 0).a=0 ∧ opcode (pair b) 0+1=2 := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> decide
  have u := raw (smallRoom l) f
  rw [a.1,a.2.1,a.2.2.1] at u
  exact ⟨(found (small l) f).mpr rfl,(issued (small l) f).mpr a.2.2.2.symm,
    (earliest u.1).mpr rfl,u.2⟩

theorem explicit {b : Nat} (l : b<2) :
    Rule30.run (twin b) 232740 (-108408)=true ∧
    Rule30.run (twin b) 232770 (-108378)=false ∧
    Rule30.run (twin b) 232775 (-108372)=(b != 0) := by
  obtain ⟨_,_,⟨u,v⟩,z⟩ := paired l
  exact ⟨v 0 (by decide),u,z⟩

theorem cannot (e : Nat → Int) (w : Wall e) :
    let p := probe 4 2 0 0 0 0
    let q := probe 4 2 0 0 0 1
    let s := flag 4 2 0 0 0 1
    (¬(bit e q=tap (twin 1) q ∧ bit e s=tap (twin 1) s)) ∧
    (¬((!bit e p)=tap (twin 1) p ∧ (!bit e q)=tap (twin 1) q)) := by
  have h := smallRoom (b:=1) (by decide)
  have f : Live (twin 1) (pair 1) 4 0 := seed ..
  exact ⟨noWall h f (by decide) e w,reversed h f e w⟩

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
