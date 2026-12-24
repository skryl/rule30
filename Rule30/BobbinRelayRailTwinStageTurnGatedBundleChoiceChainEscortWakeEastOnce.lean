import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEastFind

/-!
At any chosen eligible epoch a single finite detector accepts exactly that epoch among all periods of the same ongoing row. It requires no finite observation cutoff for later rivals.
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

variable {M : Machine} {G i k j : Nat}

def detector (M : Machine) (G i k j : Nat) :=
  let z := address G M.d i k
  recognizes G M.d z (fun t =>
    sensor (Spine.rowAt M G i) G M.d (M.d*i) (marginAt G M.d z) (duration G M.d*j+t))

theorem contact (h : Room M G) (i k j : Nat) :
    detector M G i k j ↔ test (target M G i j) G M.d (address G M.d i k) := by
  dsimp only [detector]
  have t : ∀u,sensor (Spine.rowAt M G i) G M.d (M.d*i)
      (marginAt G M.d (address G M.d i k)) (duration G M.d*j+u)=
    viewAt (target M G i j) (trajectory G M.d (address G M.d i k)) u :=
    fun _ => passage h _ _ _ _ _
  rw [funext t]
  exact sight h _ (by unfold address initialEnd;omega)

theorem increasingAt (h : Room M G) (l : j<k) :
    address G M.d i j<address G M.d i k := by
  have e := Nat.mul_lt_mul_of_pos_left l (show 0<length G M.d by rw [spanEq];exact wide h)
  unfold address
  omega

/-- All competitors, including arbitrarily late ones, are rejected. The prescribed
epoch may be as large as desired but both the margin and the tested packet depend on it. -/
theorem once (h : Room M G) (l : i≤k) (j : Nat) :
    detector M G i k j ↔ j=k := by
  rw [contact h]
  constructor
  · intro t
    rcases Nat.lt_trichotomy j k with e|e|e
    · have v := increasingAt (i:=i) h e
      have a := (endpoint M G i j).2 (↑(address G M.d i k)) (by omega)
      exact False.elim (Bool.noConfusion (t.1.symm.trans a))
    · exact e
    have v := increasingAt (i:=i) h e
    have a := (identify h (show i≤j by omega)).mp t
    omega
  rintro rfl
  exact accepted (endpoint M G i _) _ _

end East

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
