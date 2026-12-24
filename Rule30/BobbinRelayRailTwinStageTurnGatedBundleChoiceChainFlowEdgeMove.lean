import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeRamp

/-! A piecewise linear displacement extended over integer time. Over one tick it advances by one or two light-ray coordinates. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

namespace Edge

def L (d : Nat) := P d*W d
def track (d : Nat) (v : Int) := v/T d * L d + ramp d (v%T d)

theorem timePos (d : Nat) : 0<T d := Int.lt_trans (speed d).1 (speed d).2

theorem smallP (d : Nat) : P d<T d := by
  have a := (speed d).2
  have b := pPos d
  unfold bump at a
  omega

theorem within (d : Nat) (v : Int) : 0≤v%T d ∧ v%T d<T d :=
  ⟨Int.emod_nonneg _ (Int.ne_of_gt (timePos d)),Int.emod_lt_of_pos _ (timePos d)⟩

theorem evaluate (d : Nat) (k : Int) {r : Int} (l : 0≤r) (h : r<T d) :
    track d (r+T d*k)=k*L d+ramp d r := by
  have z : r/T d=0 := by
    have f := Int.ediv_nonneg l (Int.le_of_lt (timePos d))
    have g := (Int.ediv_lt_iff_lt_mul (timePos d) (a:=r) (b:=1)).mpr (by omega)
    omega
  have e := Int.ediv_add_emod r (T d)
  rw [z,Int.mul_zero,Int.zero_add] at e
  rw [track,Int.add_mul_ediv_left _ _ (Int.ne_of_gt (timePos d)),
    Int.add_mul_emod_self_left,z,e,Int.zero_add]

theorem motion (d : Nat) (v : Int) :
    P d≤track d (v+P d)-track d v ∧ track d (v+P d)-track d v≤2*P d := by
  have h := Int.ediv_add_emod v (T d)
  have a := pPos d
  have b := smallP d
  obtain ⟨e,r⟩ := within d v
  by_cases z : v%T d+P d<T d
  · have g := slope d (show v%T d≤v%T d+P d by omega)
    rw [show v+P d=v%T d+P d+T d*(v/T d) by omega,
        evaluate d _ (by omega) z,track]
    omega
  have l : 0≤v%T d+P d-T d := by omega
  have f := slope d (Int.le_of_lt r)
  have g := slope d l
  have t := (corners d).2.2
  have c := (corners d).1
  rw [show v+P d=v%T d+P d-T d+T d*(v/T d+1) by rw [Int.mul_add,Int.mul_one];omega,
    evaluate d _ l (by omega),Int.add_mul,Int.one_mul,track]
  unfold L
  omega

theorem repeatShift (d : Nat) (v : Int) :
    track d (v+P d*T d)=track d v+P d*L d := by
  rw [track,track,Int.mul_comm (P d) (T d),Int.add_mul_ediv_left _ _ (Int.ne_of_gt (timePos d)),
    Int.add_mul_emod_self_left,Int.add_mul]
  omega

end Edge

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
