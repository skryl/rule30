import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeAxis

/-!
For any finite horizon, one pair of probes has distinct packets throughout every interval of that length.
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

open Tandem (point cost)

variable {M : Machine} {x : Row} {G i k m n L : Nat}

theorem larger (G d : Nat) (u : m≤n) : widthAt G d m≤widthAt G d n := by
  have l := Nat.mul_le_mul_left d u
  have t := Nat.mul_le_mul_left (Tandem.cycle G) l
  have r := Nat.mul_le_mul_left (181116*G) l
  dsimp only [widthAt,axis,point,reach]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega)) r

def packet (x : Row) (L : Nat) : Fin (L+1) → Bool × Bool :=
  fun t => sample x (408+L) t

theorem different (h : Room M G) (f : Active x M G i) (u : k<m) (v : m≤k+n)
    (l : widthAt G M.d n≤L) :
    packet (row x G M.d i k) L≠packet (row x G M.d i m) L := by
  obtain ⟨t,z,b⟩ := distinct h f (show 0<m-k by omega)
    (Nat.le_trans (larger G M.d (by omega)) l) k
  rw [Nat.add_sub_of_le (Nat.le_of_lt u)] at b
  exact fun e => b (congrFun e ⟨t,by omega⟩)

theorem novelty (h : Room M G) (f : Active x M G i) (n k : Nat) :
    let L := widthAt G M.d n
    ∀a b : Fin (n+1),
      packet (row x G M.d i (k+a)) L=packet (row x G M.d i (k+b)) L → a=b := by
  intro L a b e
  rcases Nat.lt_trichotomy a.val b.val with t|t|t
  · exact False.elim (different (n:=n) h f (by omega) (by omega) (Nat.le_refl L) e)
  · exact Fin.ext t
  exact False.elim (different (n:=n) h f (by omega) (by omega) (Nat.le_refl L) e.symm)

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
