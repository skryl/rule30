import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerLive

/-!
The packet and argument both update at a visit. Every sufficiently large clock alternative also has a coherent frame, leaving the second path necessary.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Trigger
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {x : Row} {i n k G d : Nat}

theorem effect (h : Supports M) (f : Live x M i) (t : Launch.horizon (width M.d)≤n) :
    Live (Flow.Relay.move x (Launch.guide (width M.d) M.d i n)) M n := by
  obtain ⟨_,y,f,rfl⟩ := f
  rw [Launch.path,moves,←Tandem.shape]
  let r := (M.d-1)*i+n
  have e : (M.d-1)*i+i=M.d*i := by
    rw [←Nat.succ_mul,show (M.d-1).succ=M.d by have := M.pos;omega]
  have u : Flow.after (page M i) r=page M n := by
    rw [shifted]
    apply samePage
    rw [show r+i=n+M.d*i by unfold r;omega,Nat.add_mul_mod_self_left]
  refine ⟨t,_,?_,rfl⟩
  rw [←u]
  apply fresh (capacity h i) f (Nat.le_add_right _ _)
  rw [Tandem.cycle,Nat.add_mul (Tandem.cost (width M.d))]
  have w := Launch.balance (wide M.d) i n M.d
  omega

def firstStep (G d : Nat) : Point := ((Launch.clockStep G d).1,(Launch.clockStep G d).2-23614)
def checkAt (G d j : Nat) := ((Launch.check G d j).1,(Launch.check G d j).2-23614)
def back (G : Nat) := Flow.Paths.join (0,23614) (Spine.beam G 1)

theorem margin (v : 2≤G) (l : 2≤d) (m : 0<i) : 23614≤(Launch.check G d i).2 := by
  have a := Nat.le_mul_of_pos_right (181116*G) (Nat.mul_pos (show 0<d-1 by omega) m)
  rw [Launch.check,Spine.formula]
  dsimp only
  omega

theorem reads (h : Supports M) (l : 2≤M.d) (f : Live x M i) (m : 0<k) (t : k≤i) :
    tap x (checkAt (width M.d) M.d k)=(k != i) := by
  obtain ⟨_,y,g,rfl⟩ := f
  have z : Flow.Paths.join (0,23614) (checkAt (width M.d) M.d k)=Launch.check (width M.d) M.d k :=
    Prod.ext (Nat.zero_add _) (Nat.add_sub_of_le (margin (wide _) l m))
  rw [home,Balanced.absolute,z,Launch.check,←Tandem.shape]
  have e : (scale (width M.d)*(M.d-1)+1)*k=scale (width M.d)*((M.d-1)*k)+k := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  rw [threshold (capacity h i) g (Nat.le_add_right _ _) (by rw [Tandem.cycle,Nat.add_mul (Tandem.cost (width M.d))];omega),
    Tandem.cycle,Nat.add_mul (Tandem.cost (width M.d))]
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,bne_iff_ne]
  omega

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
