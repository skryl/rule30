import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeLanes
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeWall

/-! Both occupied phases agree exactly. The very same external reader and the same initial origin recognize CM2 termination on a solid half-line whose endpoint only waits or moves west by one. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

namespace Edge

theorem blocks {q s len r a : Int} (v : 0≤r) (u : r<len) (w : 0≤a) (z : a<len) :
    q*len+r<s*len+a ↔ q<s ∨ (q=s ∧ r<a) := by
  have h : 0≤len := by omega
  rcases Int.lt_trichotomy q s with e|e|e
  · have m := Int.mul_le_mul_of_nonneg_right (show q+1≤s by omega) h
    rw [Int.add_mul,Int.one_mul] at m
    omega
  · subst q;omega
  have m := Int.mul_le_mul_of_nonneg_right (show s+1≤q by omega) h
  rw [Int.add_mul,Int.one_mul] at m
  omega

theorem agree (d i : Nat) : matchesAt d (solid d i) (atPoint d i) := by
  intro t s
  let v := clock d i t
  have h := interior d (within d v).1 (within d v).2
  have z : 0<1120*P d := by have := pPos d;omega
  have l : 1120*P d<L d := by
    unfold L
    rw [Int.mul_comm (P d)]
    exact Int.mul_lt_mul_of_pos_right (wide d) (pPos d)
  have low : track d v<↑s*L d ↔ base d i t<↑s := by
    have e := blocks (q:=v/T d) (s:=↑s) (len:=L d) h.1 h.2.1
      (Int.le_refl 0) (show 0<L d by omega)
    change track d v<↑s*L d ↔ v/T d<↑s
    unfold track
    omega
  have high : track d v<↑s*L d+1120*P d ↔
      base d i t<↑s ∨ base d i t=↑s ∧ v%T d<bump d := by
    rw [track,blocks (len:=L d) h.1 h.2.1 (Int.le_of_lt z) l,h.2.2]
    rfl
  have b : v%T d<bump d ↔ clock d i t<base d i t*T d+bump d := by
    have a := Int.ediv_add_emod v (T d)
    rw [Int.mul_comm] at a
    change v%T d<bump d ↔ v<v/T d*T d+bump d
    omega
  have j : (↑(Paths.width d*s:Nat) : Int)=W d*↑s := Int.ofNat_mul _ _
  have e : W d*↑s*P d=↑s*L d := by unfold L;ac_rfl
  constructor
  · rw [Bool.eq_iff_iff,tested,atPoint,scan]
    dsimp only
    rw [j,e,low,(lowPhase d s).1,(lowPhase d s).2]
    omega
  rw [Bool.eq_iff_iff,tested,atPoint,scan]
  dsimp only
  rw [Int.ofNat_add,j,show (↑(1120:Nat) : Int)=1120 by rfl,Int.add_mul,e,high,b,
      (highPhase d s).1,(highPhase d s).2]
  omega

theorem universalReader (p : Two.CM.Table) (s : Two.CM.State) :
    let x := Relay.Fixed.input p s
    let M := Relay.Fixed.policy
    let o := solid M.d (Relay.Fixed.amount x)
    (received o M ↔ Two.CM.Terminates p s) ∧
    (∀n u,Visit o M n u ↔ Visit (tap (Relay.Fixed.rowAt x)) M n u) := by
  obtain ⟨h,w⟩ := fixed p s
  exact ⟨(outcomeEq (agree _ _)).trans h,fun n u => (pathEq (agree _ _)).trans (w n u)⟩

end Edge

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
