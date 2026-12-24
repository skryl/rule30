import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellReturn

/-!
At the unique return the front now holds the successor times a lane-dependent scale.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Dwell
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {d i j : Nat} {q : Point}

def length (d n : Nat) := 2*base d*n
def initialFrame (d i j w : Nat) := frames d i j w (distance d j w)
def origin (d i j w : Nat) := Spine.beam 3 (initialFrame d i j w)

theorem long (g : 0<d) (a : 0<j) (w : Nat) : 21≤distance d j w ∧ j≤distance d j w := by
  have u := Nat.le_mul_of_pos_right (beta d) a
  have v := (measures g).2.1
  have y := Nat.le_mul_of_pos_left j (show 0<beta d by unfold beta;omega)
  unfold distance;unfold beta at *;omega

theorem arrival (g : 0<d) (l : i≤j) (w : Nat) :
    place d i j w (distance d j w)=origin d i j w := by
  have e := (line (w:=w) g l).mpr rfl
  rw [place,Spine.onLine (by decide)] at e
  rw [place,e]
  rfl

theorem returns (g : 0<d) (l : i≤j) (a : 0<j) (w : Nat) :
    back (atSlot d i j w) q ↔ q=origin d i j w := by
  rw [back,options]
  constructor
  · rintro ⟨⟨m,rfl⟩,e⟩
    rw [(line g l).mp e,arrival g l]
  rintro rfl
  refine ⟨⟨distance d j w-21,?_⟩,Spine.stationary (by decide) _⟩
  rw [Nat.add_sub_of_le (long g a w).1,arrival g l]

theorem free (g : 0<d) (l : i≤j) (w : Nat) :
    initialFrame d i j w+charge d*i=2*base d*(42*j+w) := by
  have v := account g l
  have y := (measures g).2.1
  have b : stride d*w+(base d-20)*w=2*base d*w := by
    rw [←Nat.add_mul,stride,show base d+20+(base d-20)=2*base d by omega]
  have k : 2*base d*(42*j)=2*(beta d*j) := by
    rw [Nat.mul_assoc,beta,Nat.mul_assoc 42,Nat.mul_left_comm (base d)]
  rw [Nat.mul_add (2*base d),k,initialFrame,frames,distance]
  omega

theorem quantity (s : Supported M) (l : i≤j) (u : ¬M.done j) :
    initialFrame M.d i j (delay M j)+charge M.d*i=key M j*length M.d (M.next j) := by
  rw [free M.pos l,←law s u,length,Nat.mul_left_comm]

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
