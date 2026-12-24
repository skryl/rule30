import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionSource

/-!
One fixed program, input, observer and periodic stock. Even with a
trajectory chosen specially for this instance, no single translating
silhouette with constant tails reproduces the required waiting samples.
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

namespace Collision

open Rule30.DoubleRelay.Bobbin

theorem floor (m : Nat) (u : Two.Ray.Table m) (i : Nat) :
    i / (Two.Residue.compile u).d ≤ count (Two.Residue.compile u) i := by
  let M := Two.Residue.compile u
  have l : 0<(line M i).a := by
    rw [line]
    cases e : M.lookup i with
    | none => exact M.pos
    | some v =>
      have h := Two.Residue.shape u ⟨i%M.d,Nat.mod_lt i M.pos⟩ v e
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) h.1
  change i/M.d≤count M i
  rw [count,evaluate]
  have := Nat.le_mul_of_pos_left (i/M.d) l
  omega

def exampleRow := rowAt (inputX 0)

theorem noFixed (e : Nat → Int) (paint : Int → Bool) (N : Nat)
    (w : Wall e) (b : Bounded paint N) :
    ¬ Covers exampleRow budget radix e paint := by
  intro v
  have z := interpreterRows.pos
  let n := (N+2)*interpreterRows.d
  obtain ⟨k,t⟩ := reachesWord n
  have f : Live exampleRow interpreterRows budget (wordX 0) := loads _
  have c := limit interpreterRoom f w b v k
  rw [t] at c
  have l : N+2≤wordX n/interpreterRows.d := (Nat.le_div_iff_mul_le z).mpr (packedX n)
  have r : N+2≤N+1 := Nat.le_trans l (Nat.le_trans
    (floor _ Universal.program (wordX n)) c)
  omega

end Collision

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
