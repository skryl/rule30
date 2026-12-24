import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedLand

/-!
The full table-independent protocol selects a unique return event. The
closed formula for this event is used only in the correctness proof.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

open Flow.Paths (Point)

variable {M : Machine} {G i d : Nat} {x : Row} {p : Point}

/-- Four coincidence tests and raw scans. The only inputs to the
observer are the row and the two dimensions. Each unbounded index in
the definition labels elapsed strides of one marker. No index is fed
to another path as a numeric parameter in the protocol. -/
def route (x : Row) (G d : Nat) (p : Point) :=
  ∃ k j t m n b c y v z w,
    let r := k%d
    let a := action d j
    Scan x G d k j t m n ∧
    guide G d r k c=beacon G d r b ∧
    catchup G d a r m n y=ahead G d a r m v ∧
    follower G d a r m v z=main G d r b w ∧
    p=main G d r b w

theorem landing (h : Fits M G) (f : Live x M G i) :
    route x G M.d p ↔ p=endpoint G M.d i (M.next i) := by
  have g := positive h
  have l := M.pos
  have u := (bounded h i).2.2
  have r := Nat.mod_lt i l
  constructor
  · rintro ⟨k,j,t,m,n,b,c,y,v,z,w,s,a,e,q,rfl⟩
    obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := (steering h f).mp s
    subst k j t m n
    obtain ⟨a₁,a₂⟩ := (docked g l).mp a
    subst b c
    obtain ⟨e₆,e₇⟩ := (passed g l).mp e
    subst y v
    rw [(order M i).1] at q
    obtain ⟨rfl,_⟩ := (landed g r u).mp q
    exact arrive ..
  rintro rfl
  refine ⟨i,opcode M i+1,i,i,M.next i,i,i,M.next i,M.next i,
    wait G M.d (line M i).a (i%M.d) i,M.next i,?_⟩
  dsimp only
  refine ⟨(steering h f).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩,(docked g l).mpr ⟨rfl,rfl⟩,
    (passed g l).mpr ⟨rfl,rfl⟩,?_,(arrive ..).symm⟩
  rw [(order M i).1]
  exact (landed g r u).mpr ⟨rfl,rfl⟩

theorem firstRoute (h : Fits M G) (f : Live x M G i) :
    ∃p,route x G M.d p :=
  ⟨_,(landing h f).mpr rfl⟩

theorem single (h : Fits M G) (f : Live x M G i)
    {q : Point} (s : route x G M.d p) (v : route x G M.d q) : p=q :=
  ((landing h f).mp s).trans ((landing h f).mp v).symm

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
