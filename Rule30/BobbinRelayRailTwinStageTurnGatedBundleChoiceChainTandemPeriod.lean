import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTandemRoute

/-!
The count-dependent displacements use only two bounded phase cycles.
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

variable {G d : Nat}

def jump (f : Nat → Nat) (k : Nat) := f (k+1)-f k

theorem periodic {f : Nat → Nat} {T z : Nat} (h : ∀k,f (k+T)=f k+z) (k : Nat) :
    jump f (k+T)=jump f k := by
  rw [jump,jump,show k+T+1=k+1+T by omega,h,h]
  omega

theorem clockOne (v : 2≤G) (k : Nat) :
    jump (coarse G) (k+cycle G)=jump (coarse G) k ∧
    phase G (k+cycle G)=phase G k := by
  have h : ∀k,coarse G (k+cycle G)=coarse G k+1 := by
    intro n
    rw [coarse,coarse,Nat.add_div_right _ (positive v).2.2]
  exact ⟨periodic h k,by rw [phase,phase,Nat.add_mod_right]⟩

theorem clockTwo (v : 2≤G) (p : 0<d) (a c t : Nat) :
    jump (wheel G d a c) (t+d*cycle G)=jump (wheel G d a c) t ∧
    residue G d a c (t+d*cycle G)=residue G d a c t := by
  have u := (positive v).2.2
  have b : ∀k,a*(k+d*cycle G)+c=a*k+c+(d*cycle G)*a := by
    intro k
    rw [Nat.mul_add,Nat.mul_comm a (d*cycle G)]
    omega
  have h : ∀k,wheel G d a c (k+d*cycle G)=wheel G d a c k+(d+a) := by
    intro k
    rw [wheel,wheel,b,coarse,coarse,Nat.add_mul_div_left _ _ (Nat.mul_pos p u),
      Nat.mul_comm d (cycle G),Nat.add_mul_div_left _ _ u]
    omega
  refine ⟨periodic h t,?_⟩
  rw [residue,residue,b,Nat.mul_assoc d,Nat.add_mul_div_left _ _ p,phase,phase,
    Nat.add_mul_mod_self_left]

theorem width (v : 2≤G) (p : 0<d) (a c i t : Nat) :
    phase G i<cycle G ∧ residue G d a c t<cycle G ∧ 0<d*cycle G :=
  ⟨Nat.mod_lt _ (positive v).2.2,Nat.mod_lt _ (positive v).2.2,Nat.mul_pos p (positive v).2.2⟩

theorem rising (f : Nat → Nat) (k : Nat) (l : f k≤f (k+1)) : f (k+1)=f k+jump f k :=
  by rw [jump];omega

end Tandem

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
