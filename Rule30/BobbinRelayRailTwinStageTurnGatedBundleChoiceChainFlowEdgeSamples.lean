import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeField

/-! The two probe phases reduce to linear inequalities on the half-line field. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

namespace Edge

def atPoint (d i : Nat) (p : Point) := bit d i p.1 p.2

theorem lowPhase (d s : Nat) :
    (W d*↑s)/W d=↑s ∧ (W d*↑s)%W d=0 := by
  have p := Int.ne_of_gt (widthPos d)
  constructor
  · exact Int.mul_ediv_cancel_left _ p
  simp

theorem highPhase (d s : Nat) :
    (W d*↑s+1120)/W d=↑s ∧ (W d*↑s+1120)%W d=1120 := by
  have p := Int.ne_of_gt (widthPos d)
  have h := wide d
  have k : 1120/W d=0 := by
    have b := Int.ediv_nonneg (show (0:Int)≤1120 by omega) (show 0≤W d by omega)
    have g := (Int.ediv_lt_iff_lt_mul (widthPos d) (a:=1120) (b:=1)).mpr (by omega)
    omega
  have e := Int.ediv_add_emod 1120 (W d)
  rw [k,Int.mul_zero,Int.zero_add] at e
  rw [Int.add_comm,Int.add_mul_ediv_left _ _ p,Int.add_mul_emod_self_left,k,e]
  exact ⟨by omega,rfl⟩

theorem phase (d i s k : Nat) :
    clock d i (K d*↑s+15*↑k)=
    ↑s*T d+15*(P d*↑k-P d*↑i-↑s) := by
  rw [clock,T,Int.mul_sub,Int.mul_add,Int.mul_left_comm (P d) 15,
      Int.mul_left_comm (P d) 15,Int.mul_add (↑s : Int),Int.mul_comm _ 15,
      show P d*(K d*↑s)=↑s*(K d*P d) by ac_rfl]
  omega

theorem body (d i s k : Nat) :
    atPoint d i (stamp d s k)=true ↔ (d+1)*k<(d+1)*i+s := by
  dsimp only [atPoint,stamp,bit]
  rw [Int.ofNat_mul,show ↑(Paths.width d)=W d by rfl,(lowPhase d s).1,(lowPhase d s).2,
      if_neg (by decide : (0:Int)≠1120)]
  rw [show (↑(cost d*s+15*k : Nat) : Int)=K d*↑s+15*↑k by simp [K],phase,decide_eq_true_eq]
  rw [←Int.ofNat_lt,Int.ofNat_add,Int.ofNat_mul,Int.ofNat_mul]
  unfold P
  omega

theorem after (d i s k : Nat) :
    atPoint d i (Paths.join (stamp d s k) (780,1120))=true ↔ (d+1)*k<(d+1)*i+s+1 := by
  dsimp only [atPoint,Paths.join,stamp,bit]
  have u : (↑(Paths.width d*s+1120:Nat) : Int)=W d*↑s+1120 := by simp [W]
  have w : (↑(cost d*s+15*k+780:Nat) : Int)=K d*↑s+15*↑k+780 := by simp [K]
  have t (x : Int) : clock d i (x+780)=clock d i x+780*P d := by
    rw [clock,clock,show x+780-15*↑i=x-15*↑i+780 by omega,Int.mul_add,Int.mul_comm _ 780]
  rw [u,(highPhase d s).1,(highPhase d s).2,if_pos rfl,w,t,phase,decide_eq_true_eq]
  rw [←Int.ofNat_lt,Int.ofNat_add,Int.ofNat_add,Int.ofNat_mul,Int.ofNat_mul]
  unfold bump P
  omega

end Edge

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
