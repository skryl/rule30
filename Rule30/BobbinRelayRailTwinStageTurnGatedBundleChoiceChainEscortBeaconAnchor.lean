import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconImage

/-!
The proper launch always falls in a reserved state, and its phase identifies the incoming lane.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Beacon
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

open Two.Ray (Table)
variable {m i j h z : Nat} {u : Table m}

def anchor (M : Machine) (i j : Nat) := Dwell.initialFrame M.d i j (Dwell.delay M j)

theorem locked (u : Table m) (h z : Nat) :
    ((machine u).d+1)*h*(7*z+1)%7=h%7 := by
  rw [size,show 882*(m+1)+1=1+7*(126*(m+1)) by omega,
    Nat.mul_mod,Nat.mul_mod (1+7*_),
    Nat.add_mul_mod_self_left,show 7*z+1=1+7*z by omega,Nat.add_mul_mod_self_left]
  simp

theorem scaled (u : Table m) (h z : Nat) :
    h*Dwell.length (machine u).d (21*(7*z+1))=
      Dwell.span (machine u).d*(((machine u).d+1)*h*(7*z+1)) := by
  rw [Dwell.length,Dwell.span,Dwell.base,show 42=2*21 by decide]
  ac_rfl

theorem position (v : Valid m j) (b : i≤j) (l : ¬(machine u).done j) :
    ∃q,anchor (machine u) i j=Dwell.span (machine u).d*q ∧
      q%7=Dwell.key (machine u) j%7 := by
  obtain ⟨z,r⟩ := format (update v l)
  have w := Dwell.quantity (supports u) b l
  rw [r,scaled,Dwell.charge,Nat.mul_assoc] at w
  have p := (Dwell.measures (machine u).pos).2.2.1
  let n := ((machine u).d+1)*Dwell.key (machine u) j*(7*z+1)
  change _=Dwell.span (machine u).d*n at w
  have y : (machine u).d*i≤n := Nat.le_of_mul_le_mul_left (by
    rw [←w];omega) p
  obtain ⟨q,t⟩ := Nat.exists_eq_add_of_le y
  rw [t,Nat.mul_add (Dwell.span _)] at w
  have e := locked u (Dwell.key (machine u) j) z
  change n%7=_ at e
  rw [t,size,show 882*(m+1)*i+q=q+7*(126*((m+1)*i)) by rw [Nat.mul_assoc];omega,
    Nat.add_mul_mod_self_left] at e
  exact ⟨q,by unfold anchor;omega,e⟩

end Escort.Beacon

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
