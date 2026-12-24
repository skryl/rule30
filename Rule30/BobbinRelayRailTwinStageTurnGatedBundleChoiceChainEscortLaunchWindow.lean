import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchFixed

/-!
Any two orbits with the same finite stationary word have exactly the same available data trajectory, irrespective of every other cell or date.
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

namespace Launch

variable {M : Machine} {x y : Row} {G d i k a z w : Nat} {p : Point}

def Same (x y : Row) (G : Nat) :=
  ∀t≤horizon G,Rule30.run x t 408=Rule30.run y t 408

theorem initialEq (e : Same x y G) : x 408=y 408 := e 0 (Nat.zero_le _)

theorem congruent {u v : Nat → Bool} (e : ∀j≤k,u j=v j) :
    Charged.First u k ↔ Charged.First v k := by
  rw [Charged.First,Charged.First,e k (Nat.le_refl _)]
  constructor
  · rintro ⟨b,y⟩
    exact ⟨b,fun j l => (e j (Nat.le_of_lt l)).symm.trans (y j l)⟩
  rintro ⟨b,y⟩
  exact ⟨b,fun j l => (e j (Nat.le_of_lt l)).trans (y j l)⟩

theorem fromWindow (q : Same x y G) (l : a<G) (m : z≤G) (n : w<G) :
    Fields x G a z w ↔ Fields y G a z w := by
  rw [Fields,Fields]
  have o : ∀j≤a+1,(!op x j)=(!op y j) := by
    intro j b
    have := (duration (21796*j)).2.1
    rw [op,op,headBit,headBit,q _ (by unfold horizon;omega)]
  have b : ∀j≤z,weight x G j=weight y G j := by
    intro j u
    have := (duration (45279*G+1687*j)).2.1
    rw [weight,weight,headBit,headBit,q _ (by unfold horizon;omega)]
  have c : ∀j≤w,(!pay x G j)=(!pay y G j) := by
    intro j u
    have := (duration (90558*G+21796*j)).2.1
    rw [pay,pay,headBit,headBit,q _ (by unfold horizon;omega)]
  rw [congruent o,congruent b,congruent c]

theorem stationary (e : Same x y G) :
    Data x G d p ↔ Data y G d p := by
  refine exists_congr fun a => exists_congr fun z => exists_congr fun w => ?_
  rw [fromWindow e a.isLt (Nat.le_of_lt_succ z.isLt) w.isLt]

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
