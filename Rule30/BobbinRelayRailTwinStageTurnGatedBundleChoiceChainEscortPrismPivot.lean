import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrism

/-!
Start with half the old charge and arguments divisible by 21.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Prism
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Beacon (Valid)
open Two.Ray (Table)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

variable {M : Machine} {x : Row} {i j d k w : Nat}

def half (d : Nat) := 504000*d*d
def bias (d i : Nat) := half d*i
def start (d : Nat) := Dwell.beta d*21-Dwell.charge d

theorem doubled (d i : Nat) : 2*bias d i=Dwell.charge d*i := by
  rw [bias,half,Dwell.charge,Dwell.span,Dwell.cell]
  simp only [←Nat.mul_assoc]

theorem tilt (d : Nat) : 2*half d=Dwell.charge d := by
  simpa only [bias,Nat.mul_one] using doubled d 1

theorem range (g : 0<d) (a : 0<i) (b : 21*i≤j) :
    1008000≤Dwell.frame d i j ∧ 2*bias d i≤Dwell.frame d i j := by
  have h := Dwell.account g (show i≤j by omega)
  have v := Nat.mul_le_mul_left (Dwell.beta d) b
  have t := (Dwell.measures g).2.2.2.2
  rw [Nat.mul_left_comm _ 21,t,Nat.add_mul] at v
  rw [t] at h
  have z := Nat.le_mul_of_pos_right (Dwell.span d) a
  rw [doubled]
  unfold Dwell.span Dwell.cell at *
  omega

def pivot (c : Nat) : Point := (15*c,0)
def turn (x : Row) (c : Nat) := Flow.Relay.move x (pivot c)
def down (c : Nat) (p : Point) : Point := (p.1-15*c,p.2)

theorem current (f : Dwell.ready x M i) :
    Trigger.Active (turn x (bias M.d i)) 3 (Dwell.tape M) (bias M.d i) := by
  have e := doubled M.d i
  have v := Dwell.active (b:=bias M.d i) f 0 (by omega)
  have k : 14*0+Dwell.charge M.d*i-bias M.d i=bias M.d i := by omega
  have r : beat 3 0 (bias M.d i)=pivot (bias M.d i) := by
    rw [Beacon.stamp,pivot,Nat.mul_zero,Nat.zero_add]
  rw [k,r] at v
  exact v

theorem reach (d i j w k : Nat) :
    12*Dwell.frames d i j w k+2*bias d i≤Dwell.cost d i j w k ∧
    Dwell.cost d i j w k≤14*Dwell.frames d i j w k+2*bias d i := by
  have u := Dwell.balance d i j w k
  have g := Nat.mul_le_mul_right w (show 20≤Dwell.stride d by unfold Dwell.stride;omega)
  rw [doubled]
  unfold Dwell.frames at *
  omega

theorem divides (p : 0<d) (g : 12343 ∣ d) (b : i≤j) (w : Nat) :
    24686 ∣ Dwell.initialFrame d i j w+2*bias d i := by
  rw [doubled,Dwell.free p b]
  obtain ⟨v,q⟩ := g
  rw [Dwell.base,Dwell.cell,q]
  refine ⟨24000*v*(12343*v+1)*(42*j+w),?_⟩
  rw [show 24686=2*12343 by decide]; ac_rfl

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
