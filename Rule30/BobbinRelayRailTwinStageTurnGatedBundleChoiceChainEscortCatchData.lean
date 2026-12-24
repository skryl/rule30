import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchFields

/-!
One data probe walks its own first-low trajectory, reads three serial bounded fields and follows one chosen return path.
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

variable {M : Machine} {G d i a c z w : Nat} {x : Row} {p q : Point}

def turnBack (G d a c : Nat) (e : Point) :=
  Flow.Paths.join (Flow.Paths.join e (beam G c)) (west G (pointOf G d a 1))

def Data (x : Row) (G d : Nat) (p : Point) :=
  ∃e, first x G (dataStep G d) e ∧
    ∃a : Fin G, ∃z : Fin (G+1), ∃w : Fin G,
      let c := Spine.offset d z w/2
      Fields (Flow.Relay.move x e) G a z w ∧ 0<c ∧
      Ray (turnBack G d (a.val/2) c e) (pointOf G d (a.val/2) 1) p

theorem track (y : west G q=atLow G d i) :
    Ray (turnBack G d a c q) (pointOf G d a 1) p ↔ ∃t,chase G d a c i (t+1)=p := by
  have b : chase G d a c i 1=turnBack G d a c q := by
    rw [turnBack,reverse,west,←Balanced.associating,
      show Flow.Paths.join (0,mark G) q=atLow G d i from y]
    rfl
  exact along (fun t => chase G d a c i (t+1)) b
    (fun t => (strides G d a c i (t+1) 0).1)

theorem wire (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (l : ¬M.done i) (y : west G p=atLow G M.d i) :
    Fields (Flow.Relay.move (shore x G) p) G a z w ↔
    a=(Charged.line M i).a ∧ z=Balanced.weight M i ∧ w=payment M i := by
  rw [shore,Flow.Relay.joined,show Flow.Paths.join (0,mark G) p=atLow G M.d i from y]
  exact fields h g v f l

theorem dataPath (h : Room M G) (g : Growing M) (s : Halves M) (v : 2≤G)
    (f : repeatable x M G i) (u : 0<i) (l : ¬M.done i) :
    Data (shore x G) G M.d p ↔
      ∃t,chase G M.d ((Charged.line M i).a/2) (Spine.gain M i/2) i (t+1)=p := by
  constructor
  · rintro ⟨e,r,a,z,w,y,_,b⟩
    have a₁ := dataTurn h v f u r
    obtain ⟨e₁,e₂,e₃⟩ := (wire h g v f l a₁).mp y
    rw [e₁,e₂,e₃,track a₁] at b
    exact b
  intro d
  obtain ⟨e,r,y⟩ := dataExists h v f u
  have a₁ := (Spine.active h g l).2
  obtain ⟨z₁,w₁⟩ := (h.2 i).2
  refine ⟨e,r,⟨_,a₁⟩,⟨Balanced.weight M i,by omega⟩,⟨_,w₁⟩,?_,(half g s l).1,?_⟩
  · exact (wire h g v f l y).mpr ⟨rfl,rfl,rfl⟩
  exact (track y).mpr d

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
