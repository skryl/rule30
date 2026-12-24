import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchContact

/-!
The probes launch on the common pin and skip the known initial high. Their first displacement corrects the westward offset and the rest of each scan runs unchanged.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Catch
open Flow.Paths (join)

variable {x : Row} {p s q : Point} {G : Nat}

def inset (G : Nat) (p : Point) : Point := (p.1,p.2-mark G)
def west (G : Nat) (p : Point) : Point := Flow.Paths.join (0,mark G) p

def first (x : Row) (G : Nat) (s p : Point) :=
  ∃q,Turn (Flow.Relay.move x (inset G s)) s q ∧
    Flow.Paths.join (inset G s) q=p

theorem openTrail (v : x 408=true) (r : Trail (Flow.Relay.move x s) s q) :
    Trail x s (Flow.Paths.join s q) := by
  induction r with
  | start =>
    have a : tap x (0,0)=true := by simpa [tap,Rule30.run] using v
    simpa [Flow.Paths.join] using Trail.follow (.start (s:=s)) a
  | follow _ h ih =>
    rw [Balanced.absolute] at h
    rw [←Balanced.associating]
    exact .follow ih h

theorem closedTrail (r : Trail x s p) :
    p=(0,0) ∨ ∃q,Trail (Flow.Relay.move x s) s q ∧ Flow.Paths.join s q=p := by
  induction r with
  | start => exact .inl rfl
  | follow _ h ih =>
    right
    rcases ih with e|⟨t,u,e⟩
    · exact ⟨_,.start,by simp [e,Flow.Paths.join]⟩
    subst_vars
    rw [←Balanced.absolute] at h
    exact ⟨_,.follow u h,(Balanced.associating ..).symm⟩

theorem shiftTo (l : mark G≤s.2) :
    west G (inset G s)=s := by
  apply Prod.ext
  · exact Nat.zero_add s.1
  exact Nat.add_sub_of_le l

theorem bypass (l : mark G≤s.2) (v : x 408=true) (r : first (shore x G) G s p) :
    Turn x s (west G p) := by
  obtain ⟨q,⟨a,b⟩,rfl⟩ := r
  have y : Flow.Relay.move (shore x G) (inset G s)=Flow.Relay.move x s := by
    rw [shore,Flow.Relay.joined,show Flow.Paths.join (0,mark G) (inset G s)=s from shiftTo l]
  rw [y] at a b
  rw [west,←Balanced.associating,show Flow.Paths.join (0,mark G) (inset G s)=s from shiftTo l]
  exact ⟨openTrail v a,(Balanced.absolute ..).symm.trans b⟩

theorem beginAt (l : mark G≤s.2) (v : x 408=true) (r : Turn x s q) :
    ∃p,first (shore x G) G s p ∧ west G p=q := by
  rcases closedTrail r.1 with e|⟨a,t,q₁⟩
  · have y := r.2
    simp [e,tap,Rule30.run,v] at y
  subst q
  have y : Flow.Relay.move (shore x G) (inset G s)=Flow.Relay.move x s := by
    rw [shore,Flow.Relay.joined,show Flow.Paths.join (0,mark G) (inset G s)=s from shiftTo l]
  refine ⟨_,⟨a,?_,rfl⟩,?_⟩
  · rw [y]
    exact ⟨t,(Balanced.absolute ..).trans r.2⟩
  rw [west,←Balanced.associating,show Flow.Paths.join (0,mark G) (inset G s)=s from shiftTo l]

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
