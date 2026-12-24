import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeMove

/-! A single boundary. To its west all cells are high. To its east all are low. Each tick it either stays or moves west one site, with a fixed periodic sequence of moves. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

namespace Edge

def endAt (d i t : Nat) := (↑t : Int)+407-track d (clock d i t)/P d
def single (d i t : Nat) (x : Int) := decide (x≤endAt d i t)
def solid (d i : Nat) (p : Point) := single d i p.1 (↑p.1+408-↑p.2)

theorem tested (d i : Nat) (p : Point) :
    solid d i p=true ↔ track d (clock d i p.1)<↑p.2*P d := by
  rw [solid,single,decide_eq_true_eq,endAt,←Int.ediv_lt_iff_lt_mul (pPos d)]
  omega

theorem steps (d i t : Nat) :
    endAt d i (t+1)=endAt d i t ∨ endAt d i (t+1)=endAt d i t-1 := by
  let u := clock d i t
  have h := motion d u
  have a := Int.ediv_le_ediv (pPos d) (show track d u+P d*1≤track d (u+P d) by omega)
  have b := Int.ediv_le_ediv (pPos d) (show track d (u+P d)≤track d u+P d*2 by omega)
  rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt (pPos d))] at a b
  have v : clock d i ↑(t+1 : Nat)=u+P d := by
    rw [clock,show (↑(t+1:Nat):Int)-15*↑i=(↑t-15*↑i)+1 by omega,Int.mul_add,Int.mul_one]
    rfl
  rw [endAt,endAt,v]
  unfold u at *
  omega

theorem drift (d i t : Nat) : endAt d i (t+ticks d)=endAt d i t-west d := by
  have a : clock d i ↑(t+ticks d:Nat)=clock d i ↑t+P d*T d := by
    rw [Int.ofNat_add,dateEq,clock,clock,show ↑t+T d-15*↑i=↑t-15*↑i+T d by omega,Int.mul_add]
  rw [endAt,endAt,a,repeatShift,Int.add_mul_ediv_left _ _ (Int.ne_of_gt (pPos d)),
    Int.ofNat_add,dateEq,west,L,Int.mul_comm (W d) (P d)]
  omega

theorem periodicMotion (d i t : Nat) :
    endAt d i (t+ticks d+1)-endAt d i (t+ticks d)=endAt d i (t+1)-endAt d i t := by
  rw [show t+ticks d+1=t+1+ticks d by omega,drift,drift]
  omega

theorem translates (d i j t : Nat) :
    endAt d (i+j) (t+15*j)=endAt d i t+15*↑j := by
  have a : clock d (i+j) ↑(t+15*j : Nat)=clock d i t := by
    rw [clock,clock,show (↑(t+15*j:Nat):Int)-15*↑(i+j:Nat)=↑t-15*↑i by omega]
  rw [endAt,a,endAt]
  omega

end Edge

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
