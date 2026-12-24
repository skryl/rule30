import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEastTest

/-!
The spatial certificate applies at every actual clock turn, including the first and the last, on every installed register.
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

variable {M : Machine} {x : Row} {G i k n : Nat} {p q b : Point} {z : Int}

theorem advance (G d i k n : Nat) :
    Flow.Paths.join (axis G d i k) (axis G d 0 n)=axis G d i (k+n) := by
  rw [axis,axis,axis,Tandem.sum,Nat.mul_add d,Nat.mul_add (Tandem.cycle G),Nat.add_zero,
    show Tandem.cycle G*(d*k)+i+Tandem.cycle G*(d*n)=
      Tandem.cycle G*(d*k)+Tandem.cycle G*(d*n)+i by omega]

theorem reached (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p) :
    ∃j,i≤j ∧ start M G i k p=axis G M.d (M.d*i) j := by
  induction r with
  | first =>
    exact ⟨2*i,by omega,by simp [start,iterateSource,bell,checkPoint,Flow.Paths.join]⟩
  | @next k p u t a b ih =>
    obtain ⟨j,l,y⟩ := ih
    have c := consecutive h g v f t (Visit.next t a b)
    rw [y,advance] at c
    exact ⟨_,by omega,c⟩

def seen (x : Row) (G d : Nat) (b : Point) (z : Int) :=
  test (Flow.Relay.move x b) G d z

theorem visible (h : Room M G) (g : Growing M) (v : 2≤G)
    (r : Visit (Spine.rowAt M G i) G M.d k p)
    (u : knocks (Spine.rowAt M G i) G M.d p b) :
    seen (Spine.rowAt M G i) G M.d b z ↔ Last (Flow.Relay.move (Spine.rowAt M G i) b) z := by
  have f : repeatable (Spine.rowAt M G i) M G i := Balanced.loadedRow ..
  obtain ⟨j,l,y⟩ := reached h g v f r
  rw [←(only h g v f r).mp u,y]
  exact exactTest h l

theorem existence (h : Room M G) (g : Growing M) (v : 2≤G)
    (r : Visit (Spine.rowAt M G i) G M.d k p)
    (u : knocks (Spine.rowAt M G i) G M.d p b) :
    ∃z,seen (Spine.rowAt M G i) G M.d b z := by
  have f : repeatable (Spine.rowAt M G i) M G i := Balanced.loadedRow ..
  obtain ⟨j,l,y⟩ := reached h g v f r
  obtain ⟨a,_,l₁⟩ := bounded h l
  rw [←(only h g v f r).mp u,y]
  exact ⟨a,accepted l₁ _ _⟩

end East

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
