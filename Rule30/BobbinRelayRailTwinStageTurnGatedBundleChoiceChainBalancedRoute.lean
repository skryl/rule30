import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedLand

/-!
An unscaled input and four meetings. There is exactly one launch of
the next invocation. No phase clock is present in the observer.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Flow.Paths (Point)

variable {M : Machine} {G i : Nat} {x : Row} {p : Point}

/-- The only data branch outside the scans is chosen by the bounded
opcode. The other indices count strides up to coincidences. They are
never used to select paths, offsets or the next instruction. -/
def route (x : Row) (G d : Nat) (p : Point) :=
  ∃ k j t m u b c y v z w,
    let a := Charged.action d j
    steer x G d k j t m u ∧
    guide G d k c=beacon G d b ∧
    signal G d u y=rack G d a m v ∧
    follower G d a m v z=main G d b w ∧
    p=main G d b w

theorem landing (h : Room M G) (f : Active x M G i) :
    route x G M.d p ↔ p=main G M.d i (M.next i) := by
  have g := positive h
  have l := M.pos
  have a := stride h i
  constructor
  · rintro ⟨k,j,t,m,v,b,c,y,z,n,w,s,a₁,e,q,rfl⟩
    obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := (steered h f).mp s
    subst k j t m v
    obtain ⟨b₁,b₂⟩ := (docked g l).mp a₁
    subst b c
    rw [(Charged.order M i).1] at e q
    obtain ⟨e₆,e₇⟩ := (met g l).mp e
    subst z y
    obtain ⟨rfl,_⟩ := (landed g l h.1 a).mp q
    rfl
  rintro rfl
  refine ⟨i,Charged.opcode M i+1,i,i,prize G M.d (Charged.line M i).a i (M.next i),
    i,i,M.next i,M.next i,i,M.next i,?_⟩
  dsimp only
  refine ⟨(steered h f).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩,(docked g l).mpr ⟨rfl,rfl⟩,?_,?_,rfl⟩
  · rw [(Charged.order M i).1]
    exact (met g l).mpr ⟨rfl,rfl⟩
  rw [(Charged.order M i).1]
  exact (landed g l h.1 a).mpr ⟨rfl,rfl⟩

theorem firstRoute (h : Room M G) (f : Active x M G i) : ∃p,route x G M.d p :=
  ⟨_,(landing h f).mpr rfl⟩

theorem single (h : Room M G) (f : Active x M G i)
    {q : Point} (s : route x G M.d p) (v : route x G M.d q) : p=q :=
  ((landing h f).mp s).trans ((landing h f).mp v).symm

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
