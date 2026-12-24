import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTandemClock

/-!
The successful field values determine the carry phases. Both paths
end at a complete number of table periods.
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

variable {M : Machine} {G i d a c : Nat}

theorem offsetBound (h : Room M G) (i : Nat) : Spine.gain M i<cycle G := by
  have := (h.2 i).2.2
  have := h.1
  have := M.pos
  unfold Spine.gain Spine.offset invoice cycle cost
  split <;> omega

theorem compiled (g : Growing M) (l : ¬M.done i) :
    (Charged.line M i).a*i+Spine.gain M i=M.d*M.next i := by
  have y := (g i l).2
  have e := Junction.cost M i
  unfold Spine.gain Spine.offset at *
  omega

theorem charge (p : 0<d) {n : Nat} (e : a*i+c=d*n) (G : Nat) :
    wheel G d a c i=coarse G i+coarse G n ∧ residue G d a c i=phase G n := by
  rw [wheel,residue,e,Nat.mul_div_cancel_left n p,←Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left n p]
  exact ⟨rfl,rfl⟩

theorem covered (p : 0<d) (G i a c : Nat) :
    ∃j,endFrame G d a c i i=d*j := by
  let x := phase G i
  let y := residue G d a c i
  refine ⟨8*coarse G i+(x/scale G+1)+2*i+4*wheel G d a c i+(y/scale G+1),?_⟩
  dsimp only [endFrame,reach,outward,extra,correction,scan,x,y]
  simp only [Nat.mul_add]
  rw [Nat.sub_mul,Nat.one_mul,←Nat.mul_assoc d 2 i,Nat.mul_comm d 2]
  have r := Nat.le_mul_of_pos_left i (show 0<2*d by omega)
  omega

theorem full (p : 0<d) (G i a c k : Nat) :
    ∃j,endFrame G d a c i i+d*k=d*j := by
  obtain ⟨t,e⟩ := covered p G i a c
  exact ⟨t+k,by rw [Nat.mul_add d t k,e]⟩

theorem reaches (p : 0<d) (G i a c : Nat) (b : Bool) :
    ∃j,endFrame G d a c i i+drift G d b i=d*j := by
  cases b
  · rw [drift,if_neg (by decide),←Nat.mul_add d]
    exact full p G i a c _
  exact full p G i a c _

end Tandem

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
