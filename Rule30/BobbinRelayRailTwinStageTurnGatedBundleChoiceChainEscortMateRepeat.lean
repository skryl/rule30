import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateTape

/-!
Repeated frames retain the same two command images.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Mate
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Two.Ray (Table)
open Dwell (Supported)

theorem repeatPhase {d : Nat} (g : 0<d) (r : Nat) :
    (r+period d)%tile d=r%tile d ∧
    rank d (r+period d)=rank d r ∧ head d (r+period d)=head d r ∧
    index d (r+period d)=index d r+d := by
  have v : (r+period d)%tile d=r%tile d := by
    rw [period,pitch,Nat.mul_comm 42,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have a : localTag d (r+period d)=localTag d r := by rw [localTag,localTag,v]
  have b : right d (r+period d)=right d r := by rw [right,right,a]
  have c : head d (r+period d)=head d r := by rw [head,head,b,a]
  have z : rank d (r+period d)=rank d r := by rw [rank,rank,v,c,b]
  have e : adjust d (r+period d)=adjust d r := by rw [adjust,adjust,v,c,b,z]
  refine ⟨v,z,c,?_⟩
  have t := (size g).2.2
  have u (k : Nat) :
      (r+period d+period d*k-k)/pitch d=(r+period d*k-k)/pitch d+d := by
    have w := Nat.le_mul_of_pos_left k t.2.1
    rw [show r+period d+period d*k-k=r+period d*k-k+pitch d*d by
      rw [←show period d=pitch d*d from rfl];omega,Nat.add_mul_div_left _ _ t.1]
  rw [index,index,e]
  exact u _

theorem periodic (M : Machine) (r : Nat) : tape M (r+period M.d)=tape M r := by
  obtain ⟨v,z,c,e⟩ := repeatPhase M.pos r
  obtain ⟨a,b,l⟩ := plain (M:=M) (Nat.add_mod_right (index M.d r) M.d)
  rw [tape,tape,script,script,pattern,pattern,v,z,c,e,a,b,l]

theorem shiftTape (M : Machine) (r k : Nat) :
    Flow.after (tape M) (r+period M.d*k)=Flow.after (tape M) r := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,←ih]
    funext z
    rw [Flow.after,Flow.after,←Nat.add_assoc,periodic]

theorem reset (M : Machine) (j : Nat) :
    Flow.after (tape M) (load M.d*j)=Flow.after (tape M) (pitch M.d*j) := by
  rw [(size M.pos).2.2.2.2,Nat.add_mul,shiftTape]

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
