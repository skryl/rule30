import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineHistory

/-!
Two synchronized sensors on one ordinary Rule 30 orbit. Express time in
15-tick units and both positions in complete balanced frames.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tandem
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {M : Machine} {x : Row} {G y r p u v : Nat}

def cost (G : Nat) := 8224*G
def cycle (G : Nat) := cost G+scale G
def point (G r p : Nat) : Point := (15*p,181116*G*r)

theorem shape (G r p : Nat) :
    point G r (cost G*r+p)=beat G r p := by
  rw [Spine.formula,point,cost,Nat.mul_assoc 8224,Nat.mul_assoc 123360]
  exact Prod.ext (by dsimp;omega) rfl

theorem sum (G r p u v : Nat) :
    Flow.Paths.join (point G r p) (point G u v)=point G (r+u) (p+v) := by
  dsimp only [point,Flow.Paths.join]
  rw [Nat.mul_add,Nat.mul_add]

theorem localPoint (z : 4*v≤5*u) (l : cost G*u≤p) :
    localStep (point G v p) := by
  have y := Nat.mul_le_mul_left G z
  rw [Nat.mul_left_comm G 4,Nat.mul_left_comm G 5] at y
  rw [cost,Nat.mul_assoc] at l
  dsimp only [point,localStep]
  rw [Nat.mul_assoc]
  omega

theorem threshold (h : Room M G) (f : Active x M G y) (l : cost G*r≤p) (m : p≤cycle G*r+y) :
    tap x (point G r p)=(p != cycle G*r+y) := by
  obtain ⟨b,n,B,z,rfl⟩ := f
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [cycle,Nat.add_mul] at m
  have e := (Flow.screen z (bank M G) (Balanced.base G r)).1
  rw [(Balanced.complete h r).2.1] at e
  have t := e q (by omega)
  rw [Flow.front,(Balanced.span h r).1,(Balanced.span h r).2] at t
  rw [shape]
  refine Eq.trans t ?_
  apply Bool.eq_iff_iff.mpr
  rw [cycle,Nat.add_mul]
  simp only [bne_iff_ne]
  omega

theorem restore (h : Room M G) (f : Active x M G y) (l : cost G*r≤p)
    (m : p+v=cycle G*r+y) (s : ∃k,r=M.d*k) :
    Active (Flow.Relay.move x (point G r p)) M G v := by
  obtain ⟨b,n,B,z,rfl⟩ := f
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [cycle,Nat.add_mul] at m
  have pay : t+v=y+scale G*r := by omega
  let k := Balanced.base G r
  let a := bank M G
  obtain ⟨e,C,w,u⟩ := Flow.walk z a k
  have b₁ : Flow.state a 0 k=0 := (Balanced.complete h r).1
  have b₂ : Flow.earned a 0 k=scale G*r := (Balanced.complete h r).2.1
  have frozen : Flow.after a k=a := by
    obtain ⟨j,rfl⟩ := s
    exact Balanced.repeats h _
  have x₁ : Flow.elapsed a k=30840*(G*(4*r)) := (Balanced.span h r).1
  have x₂ : Flow.distance a k=45279*(G*(4*r)) := (Balanced.span h r).2
  rw [b₁,b₂] at w
  rw [b₁,frozen] at u
  rw [shape]
  refine ⟨_,_,_,Flow.spending w pay,?_⟩
  change Flow.view (Double.config (Flow.ready b n B 0 a) n)
    (30840*(G*(4*r))+15*t) (45279*(G*(4*r)))=
    Double.config (Flow.ready e (n+Flow.distance a k) (C+t) 0 a) (n+Flow.distance a k)
  rw [Flow.later,←x₁,←x₂,steps_add,u,Flow.delay w pay]

end Tandem

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
