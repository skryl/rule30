import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJunctionLocal

/-!
The route knows only the width, dimension, mode and fixed list of lanes.
The unique endpoint follows from three physical fields and one meeting.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Junction
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded channels weight payment)
open Flow.Paths (Point tap localStep)

variable {M : Machine} {x : Row} {G i : Nat} {b : Bool} {p : Point}
variable {s : List (Option Nat)}

def route (x : Row) (G d : Nat) (s : List (Option Nat)) (b : Bool) (p : Point) :=
  ∃l∈s,∃z w k t m,
    let a := l.getD d
    let A := rate G d b
    let V := balance G d z w
    0<z ∧ z≤G ∧ w<G ∧ fields x G d b k l z w ∧
    chase G d A a V k t=lead G d A a V m ∧ p=lead G d A a V m

theorem result (h : Room M G) (g : 2≤G) (f : Live x M G i b) (c : Balanced.cables M G s) :
    route x G M.d s b p ↔ p=endpoint M G (rate G M.d b) i := by
  constructor
  · rintro ⟨l,j,z,w,k,t,m,u,v,y,q,r,rfl⟩
    obtain ⟨e₁,e₂,e₃,e₄⟩ := (decoded h g f (c.2 _ j) u v y).mp q
    subst k l z w
    rw [Balanced.coefficient] at r ⊢
    obtain ⟨rfl,_⟩ := (meeting g M.pos (Balanced.stride h i)).mp r
    exact landing ..
  rintro rfl
  have u : 0<Balanced.weight M i := by unfold Balanced.weight;omega
  have v := (h.2 i).2.1
  have y := (h.2 i).2.2
  refine ⟨_,c.1 i,_,_,i,i,i,u,v,y,(decoded h g f (Balanced.fits h i) u v y).mpr
    ⟨rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · rw [Balanced.coefficient]
    exact (meeting g M.pos (Balanced.stride h i)).mpr ⟨rfl,rfl⟩
  rw [Balanced.coefficient,landing]

theorem total (h : Room M G) (g : 2≤G) (f : Live x M G i b) (c : Balanced.cables M G s) :
    ∃p,route x G M.d s b p := ⟨_,(result h g f c).mpr rfl⟩

end Junction

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
