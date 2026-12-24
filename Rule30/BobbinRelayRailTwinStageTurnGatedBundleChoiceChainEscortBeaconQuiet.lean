import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconAnchor

/-!
The last 900 d returns before a reserved label all have a low lamp. Its first high marks the proper arrival.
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
variable {d j r q m : Nat}

theorem tail (t : r<Dwell.span d*q) (e : Dwell.span d*q≤r+900*d) :
    1152*d≤Dwell.rank d r := by
  let c := Dwell.cell d
  let u := Dwell.span d*q-r
  have y : 0<u ∧ u≤900*d := by unfold u;omega
  have k : (r%c+u)%c=0 := by
    rw [Nat.mod_add_mod,show r+u=Dwell.span d*q by unfold u;omega,
      Dwell.span,Nat.mul_comm 42,Nat.mul_assoc]
    exact Nat.mul_mod_right ..
  have p : c≤r%c+u := by
    apply Nat.le_of_not_gt
    intro v
    rw [Nat.mod_eq_of_lt v] at k
    omega
  unfold Dwell.rank
  unfold c Dwell.cell at *
  omega

theorem quiet {M : Machine} (s : Supported M)
    (t : r<Dwell.span M.d*q) (e : Dwell.span M.d*q≤r+900*M.d) :
    Dwell.tape M r=0 := by
  have y := tail t e
  have := M.pos
  rw [Dwell.tape,Dwell.flag,if_neg (by omega)]
  by_cases z : M.done (Dwell.index M.d r)
  · rw [(Trigger.zero M _).mpr z]
    rfl
  have u := (Dwell.waitBounds s z).2.1
  rw [beq_eq_false_iff_ne.mpr (show Dwell.rank M.d r≠Dwell.delay M (Dwell.index M.d r) by omega)]
  simp

theorem rawGlow (M : Machine) :
    (1==Dwell.tape M (Dwell.span M.d*q))=true ↔ M.done q := by
  have z : 0<1152*M.d := Nat.mul_pos (by decide) M.pos
  have h := Dwell.read (M:=M) (m:=0) (h:=0) z (by decide) q
  rw [Dwell.flag,if_pos rfl,Dwell.offset,Nat.mul_zero,Nat.add_zero] at h
  rw [h,show ∀b : Bool,(1==b.toNat)=b by decide,beq_iff_eq,Trigger.zero]

theorem glow (u : Table m) (v : q%7≠0) :
    (1==Dwell.tape (machine u) (Dwell.span (machine u).d*q))=decide (q%7≠1) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq];exact (rawGlow _).trans (status u v)

end Escort.Beacon

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
