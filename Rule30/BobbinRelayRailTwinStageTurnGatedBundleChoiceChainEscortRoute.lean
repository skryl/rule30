import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortContact

/-!
Exact contact and terminal test. No position test against a fixed line.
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

variable {M : Machine} {x : Row} {G i : Nat} {p : Point}

/-- Each scan is independent. Only simultaneous arrival while both
are in their return states permits a new transition. -/
def route (x : Row) (G d : Nat) (p : Point) :=
  ∃ k a z w j t m,
    let c := Spine.offset d z w
    Spine.scans x G d k a z w ∧ 0<c ∧ launch x G d j ∧
    chase G d a c k t=p ∧ guide G d j m=p

def next (M : Machine) (G i : Nat) := guide G M.d i (M.d*M.next i)
def stop (x : Row) (G d : Nat) := Junction.alarm x G d false

theorem result (h : Room M G) (g : Growing M) (v : 2≤G) (f : repeatable x M G i) :
    route x G M.d p ↔ ¬M.done i ∧ p=next M G i := by
  constructor
  · rintro ⟨k,a,z,w,j,t,m,r,_,q,u,y⟩
    obtain ⟨l,k₁,a₁,z₁,w₁⟩ := (Spine.sampled h g v f).mp r
    have s := (ready h f).mp q
    subst k a z w j
    have e := ((contact v M.pos).mp (u.trans y.symm)).2
    have b := Tandem.compiled g l
    change m=Spine.gain M i+(Charged.line M i).a*i at e
    refine ⟨l,?_⟩
    rw [←y,next,show m=M.d*M.next i by omega]
  rintro ⟨l,rfl⟩
  have b := Tandem.compiled g l
  exact ⟨i,(Charged.line M i).a,Balanced.weight M i,payment M i,i,i,M.d*M.next i,
    (Spine.sampled h g v f).mpr ⟨l,rfl,rfl,rfl,rfl⟩,(g i l).2,
    (ready h f).mpr rfl,(contact v M.pos).mpr ⟨rfl,by change _=Spine.gain M i+_;omega⟩,rfl⟩

theorem stopped (h : Room M G) (v : 2≤G) (f : repeatable x M G i) :
    stop x G M.d ↔ M.done i :=
  Junction.stops h v (show Junction.Live x M G i false from f)

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
