import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchFlight

/-!
At contact the frame residue is the low digit of the new value. Only the other probe needs an unbounded first-low search.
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

variable {M : Machine} {x : Row} {G d i r a b q n : Nat}

theorem quotient (l : r<d) :
    r+d*q=i ↔ r=i%d ∧ q=i/d := by
  constructor
  · rintro rfl
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt l,Nat.zero_add]
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact Nat.mod_add_div _ _

theorem contact (v : 2≤G) (l : r<d) :
    flight G d r b a q=guide G d i n ↔
      r=i%d ∧ q=i/d ∧ n=a*(i/d)+b := by
  rw [flight,same v (by omega),quotient l]
  constructor
  · rintro ⟨⟨e,rfl⟩,y⟩
    exact ⟨e,rfl,by omega⟩
  rintro ⟨e,rfl,rfl⟩
  exact ⟨⟨e,rfl⟩,Nat.add_comm ..⟩

theorem effect (v : 2≤G) (f : Live x M G i) (n : Nat) :
    Loaded (Flow.Relay.move x (guide G M.d i n)) M G n := by
  rw [path]
  refine advance f.2 (balance v _ _ _) ?_
  have e : i+(M.d-1)*i=M.d*i := by
    rw [Nat.add_comm,←Nat.succ_mul,show (M.d-1).succ=M.d by have := M.pos;omega]
  rw [←Nat.add_assoc,e,Nat.add_comm,Nat.add_mul_mod_self_left]

def clockStep (G d : Nat) := beat G (d-1) (scale G*(d-1)+1)
def firstStep (G d : Nat) : Point := ((clockStep G d).1,(clockStep G d).2-8702)
def checkAt (G d j : Nat) :=
  ((check G d j).1,(check G d j).2-8702)

theorem margin (v : 2≤G) (l : 2≤d) (m : 0<i) : 8702≤(check G d i).2 := by
  have t := Nat.le_mul_of_pos_right (181116*G) (Nat.mul_pos (show 0<d-1 by omega) m)
  rw [check,Spine.formula]
  dsimp only
  omega

theorem reads (h : Room M G) (v : 2≤G) (l : 2≤M.d) (f : Live x M G i)
    {k : Nat} (m : 0<k) (t : k≤i) :
    tap x (checkAt G M.d k)=(k != i) := by
  obtain ⟨_,y,A,r,p,g,u,w,_,rfl⟩ := f
  have z : Flow.Paths.join (0,8702) (checkAt G M.d k)=check G M.d k := by
    have a := margin v l m
    exact Prod.ext (Nat.zero_add _) (Nat.add_sub_of_le a)
  rw [home,Balanced.absolute,z,Balanced.absolute,check,←Tandem.shape,Tandem.sum]
  have e : (scale G*(M.d-1)+1)*k=scale G*((M.d-1)*k)+k := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  have b : Tandem.cycle G*(r+(M.d-1)*k)+A=p+i+
      (Tandem.cost G*((M.d-1)*k)+scale G*((M.d-1)*k)) := by
    rw [Nat.mul_add,Tandem.cycle,Nat.add_mul,Nat.add_mul]
    unfold Tandem.cycle at w
    rw [Nat.add_mul] at w
    omega
  rw [Tandem.threshold h g (by rw [Nat.mul_add];omega) (by omega)]
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,bne_iff_ne]
  omega

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
