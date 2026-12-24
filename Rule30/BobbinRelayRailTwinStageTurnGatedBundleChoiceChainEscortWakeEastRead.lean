import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEastTurn

/-!
The unique successful finite template identifies the initial input. A translation by three whole periods per unit does the same for later registers.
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

variable {M : Machine} {x : Row} {G i k n : Nat} {p b c : Point} {z : Int}

def shiftBy (G d : Nat) (z : Int) (n : Nat) := z+↑(length G d*(3*n):Nat)

theorem distinct (h : Room M G) (z : Int) (m n : Nat) :
    shiftBy G M.d z m=shiftBy G M.d z n ↔ m=n := by
  have u : 0<length G M.d := by rw [spanEq];exact wide h
  constructor
  · intro e
    unfold shiftBy at e
    have y : length G M.d*(3*m)=length G M.d*(3*n) := by omega
    have := Nat.eq_of_mul_eq_mul_left u y
    omega
  rintro rfl
  rfl

theorem followsAt (h : Room M G) (l : i≤k)
    (r : b=axis G M.d (M.d*i) k) (w : c=Flow.Paths.join b (axis G M.d 0 (3*n)))
    (u : seen (Spine.rowAt M G i) G M.d b z) (m : Nat) :
    seen (Spine.rowAt M G i) G M.d c (shiftBy G M.d z m) ↔ m=n := by
  subst c b
  have y := (identify h l).mp u
  rw [advance]
  have q : i≤k+3*n := by omega
  have a : ↑(address G M.d i (k+3*n))=shiftBy G M.d z n := by
    rw [y,address,address,shiftBy,Nat.mul_add];omega
  exact (identify h q).trans (by rw [a,distinct h])

def firstAt (G d i : Nat) := address G d i (2*i)

theorem increasing (h : Room M G) {m : Nat} (l : i<m) :
    firstAt G M.d i<firstAt G M.d m := by
  have e := Nat.mul_lt_mul_of_pos_left (show 2*i<2*m by omega)
    (show 0<length G M.d by rw [spanEq];exact wide h)
  have b := Nat.mul_le_mul_left M.d (Nat.le_of_lt l)
  unfold firstAt address initialEnd Flow.length
  omega

theorem input (h : Room M G) (g : Growing M) (v : 2≤G)
    (a : knocks (Spine.rowAt M G i) G M.d (0,0) b) (m : Nat) :
    seen (Spine.rowAt M G i) G M.d b (firstAt G M.d m) ↔ m=i := by
  have f : repeatable (Spine.rowAt M G i) M G i := Balanced.loadedRow ..
  have e := (only h g v f Visit.first).mp a
  have y : axis G M.d (M.d*i) (2*i)=b := by
    simpa [start,iterateSource,bell,checkPoint,Flow.Paths.join] using e
  rw [←y]
  apply (identify h (show i≤2*i by omega)).trans
  change (↑(firstAt G M.d m):Int)=↑(firstAt G M.d i) ↔ m=i
  constructor
  · intro u
    rcases Nat.lt_trichotomy m i with t|t|t
    · have := increasing h t;omega
    · exact t
    · have := increasing h t;omega
  rintro rfl
  rfl

end East

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
