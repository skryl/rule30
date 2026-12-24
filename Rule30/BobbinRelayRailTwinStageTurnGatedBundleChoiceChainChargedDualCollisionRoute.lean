import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionRelease

/-!
Payment control in the full transfer now uses only the two consecutive
collision samples. The earlier credit carrier and its companion are not
queried by the observer.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

namespace Collision

open Flow.Paths (Point)

variable {M : Machine} {G i : Nat} {x : Row} {p u : Point}

/-- Start the clock at the first guard output that discharges.
The scan and the very next Rule 30 update choose its release. -/
def steer (x : Row) (G d k j t m : Nat) (u : Point) :=
  let a := action d j
  let r := k%d
  let b := offset G d a r
  opening x G k ∧ command x G k j ∧
    chase G d a b k t=needle G d a b m ∧ relay x G d a r m u

theorem steered (h : Room M G) (f : Live x M G i) {k j t m : Nat} :
    steer x G M.d k j t m u ↔
      k=i ∧ j=opcode M i+1 ∧ t=i ∧ m=i ∧
      u=Flow.Paths.join (Flow.Paths.join (output G M.d (line M i).a (i%M.d) i (M.next i))
        (post M.d (i%M.d))) skew := by
  dsimp only [steer]
  rw [found h.1 f]
  by_cases e : k=i
  · subst k
    rw [issued h.1 f]
    by_cases c : j=opcode M i+1
    · subst j
      rw [(order M i).1,hit (positive h.1) M.pos (bounded h.1 i).2.2]
      by_cases y : m=i
      · subst m
        rw [released h f]
        simp only [true_and,and_true,eq_comm (a:=t)]
      simp [y,Ne.symm y]
    simp [c]
  simp [e]

def cycle (x : Row) (G d : Nat) (p : Point) :=
  ∃ k j t m u b c y v z w,
    let r := k%d
    let a := action d j
    steer x G d k j t m u ∧
    guide G d r k c=beacon G d r b ∧
    signal G d u y=carrier G d a r m v ∧
    runout G d a r m v z=main G d r b w ∧
    p=main G d r b w

theorem routed (h : Room M G) (f : Live x M G i) :
    cycle x G M.d p ↔ p=endpoint G M.d i (M.next i) := by
  have g := positive h.1
  have l := M.pos
  have a := (bounded h.1 i).2.2
  have r := Nat.mod_lt i l
  constructor
  · rintro ⟨k,j,t,m,v,b,c,y,z,n,w,s,a₁,e,q,rfl⟩
    obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := (steered h f).mp s
    subst k j t m v
    obtain ⟨b₁,b₂⟩ := (docked g l).mp a₁
    subst b c
    rw [(order M i).1,contactAt] at e
    rw [(order M i).1,cleared l h.2] at q
    obtain ⟨e₆,e₇⟩ := (meet g l).mp e
    subst z y
    rw [Dual.fixed r h.2] at q
    obtain ⟨rfl,_⟩ := (landed g r a).mp q
    exact arrive ..
  rintro rfl
  refine ⟨i,opcode M i+1,i,i,
    Flow.Paths.join (Flow.Paths.join (output G M.d (line M i).a (i%M.d) i (M.next i)) (post M.d (i%M.d))) skew,
    i,i,M.next i,M.next i,
    wait G M.d (line M i).a (i%M.d) i,M.next i,?_⟩
  dsimp only
  refine ⟨(steered h f).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩,(docked g l).mpr ⟨rfl,rfl⟩,
    ?_,?_,(arrive ..).symm⟩
  · rw [(order M i).1,contactAt]
    exact (meet g l).mpr ⟨rfl,rfl⟩
  rw [(order M i).1,cleared l h.2,Dual.fixed r h.2]
  exact (landed g r a).mpr ⟨rfl,rfl⟩

theorem equivalentRoute (h : Room M G) (f : Live x M G i) :
    cycle x G M.d p ↔ route x G M.d p := by
  rw [routed h f,landing h.1 f]

end Collision

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
