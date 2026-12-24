import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualTrim

/-!
The signed payment controls the actual return. No front observation is
made on the payment slot. Settling the credit without the adjacent sign
would leave two distinct next origins compatible with the same scan.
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

open Flow.Paths (Point)

variable {M : Machine} {G i : Nat} {x : Row} {p u : Point}

/-- Bounded opcode and contact for the initial scan, then the signed
payment. The only output from the credit and sign tracks is a point. -/
def initial (x : Row) (G d k j t m : Nat) (u : Point) :=
  let a := action d j
  let r := k%d
  let b := offset G d a r
  opening x G k ∧ command x G k j ∧
    chase G d a b k t=needle G d a b m ∧ notify x G d a r m u

theorem started (h : Room M G) (f : Live x M G i) {k j t m : Nat} :
    initial x G M.d k j t m u ↔
      k=i ∧ j=opcode M i+1 ∧ t=i ∧ m=i ∧
      u=Flow.Paths.join (output G M.d (line M i).a (i%M.d) i (M.next i))
        (post M.d (i%M.d)) := by
  dsimp only [initial]
  rw [found h.1 f]
  by_cases e : k=i
  · subst k
    rw [issued h.1 f]
    by_cases c : j=opcode M i+1
    · subst j
      rw [(order M i).1,hit (positive h.1) M.pos (bounded h.1 i).2.2]
      by_cases y : m=i
      · subst m
        rw [sent h f]
        simp only [true_and,and_true,eq_comm (a:=t)]
      simp [y,Ne.symm y]
    simp [c]
  simp [e]

def cycle (x : Row) (G d : Nat) (p : Point) :=
  ∃ k j t m u b c y v z w,
    let r := k%d
    let a := action d j
    initial x G d k j t m u ∧
    guide G d r k c=beacon G d r b ∧
    signal G d u y=rack G d a r m v ∧
    lineUp G d a r m v z=main G d r b w ∧
    p=main G d r b w

theorem routed (h : Room M G) (f : Live x M G i) :
    cycle x G M.d p ↔ p=endpoint G M.d i (M.next i) := by
  have g := positive h.1
  have l := M.pos
  have a := (bounded h.1 i).2.2
  have r := Nat.mod_lt i l
  constructor
  · rintro ⟨k,j,t,m,v,b,c,y,z,n,w,s,a₁,e,q,rfl⟩
    obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := (started h f).mp s
    subst k j t m v
    obtain ⟨b₁,b₂⟩ := (docked g l).mp a₁
    subst b c
    rw [(order M i).1] at e q
    obtain ⟨e₆,e₇⟩ := (meet g l).mp e
    subst z y
    rw [fixed r h.2] at q
    obtain ⟨rfl,_⟩ := (landed g r a).mp q
    exact arrive ..
  rintro rfl
  refine ⟨i,opcode M i+1,i,i,
    Flow.Paths.join (output G M.d (line M i).a (i%M.d) i (M.next i)) (post M.d (i%M.d)),
    i,i,M.next i,M.next i,
    wait G M.d (line M i).a (i%M.d) i,M.next i,?_⟩
  dsimp only
  refine ⟨(started h f).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩,(docked g l).mpr ⟨rfl,rfl⟩,
    ?_,?_,(arrive ..).symm⟩
  · rw [(order M i).1]
    exact (meet g l).mpr ⟨rfl,rfl⟩
  rw [(order M i).1,fixed r h.2]
  exact (landed g r a).mpr ⟨rfl,rfl⟩

theorem equivalentRoute (h : Room M G) (f : Live x M G i) :
    cycle x G M.d p ↔ route x G M.d p := by
  rw [routed h f,landing h.1 f]

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
