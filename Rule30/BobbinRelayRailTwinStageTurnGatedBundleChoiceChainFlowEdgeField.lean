import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowFixed

/-! A comparison field with one half-line and at most one isolated bit. This is a synthetic field used to bound the information extracted by the scheduled probes. It is not a Rule 30 orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

namespace Edge

def P (d : Nat) : Int := ↑(d+1 : Nat)
def W (d : Nat) : Int := ↑(Paths.width d)
def K (d : Nat) : Int := ↑(cost d)
def T (d : Nat) := K d * P d + 15
def bump (d : Nat) := 780*P d + 15
def clock (d i : Nat) (t : Int) := P d * (t-15*↑i)
def base (d i : Nat) (t : Int) := clock d i t / T d
def bit (d i : Nat) (t w : Int) : Bool :=
  decide (clock d i t < w / W d * T d + if w % W d = 1120 then bump d else 0)

def field (d i : Nat) (t : Nat) (x : Int) :=
  bit d i (↑t) (↑t+408-x)

theorem wide (d : Nat) : 1120<W d := by unfold W Paths.width;omega
theorem widthPos (d : Nat) : 0<W d := by have := wide d;omega

theorem speed (d : Nat) : 0<bump d ∧ bump d<T d := by
  have u : 0<P d := by unfold P;omega
  have k : 780<K d := by unfold K cost;omega
  have h := Int.mul_lt_mul_of_pos_right k u
  unfold bump T;omega

theorem shift (d i : Nat) (t w : Int) :
    bit d i (t+T d) (w+W d*P d)=bit d i t w := by
  have h : clock d i (t+T d)=clock d i t+P d*T d := by
    rw [clock,clock,show t+T d-15*↑i=t-15*↑i+T d by omega,Int.mul_add]
  have v : W d≠0 := Int.ne_of_gt (widthPos d)
  rw [bit,h,Int.add_mul_ediv_left _ _ v,Int.add_mul_emod_self_left,Int.add_mul,bit]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem inputPhase (d i : Nat) (t w : Int) :
    bit d i (t+15*↑i) w=bit d 0 t w := by simp [bit,clock]

theorem plain (d i : Nat) (t w : Int) :
    base d i t < w / W d ↔ clock d i t < w / W d * T d :=
  Int.ediv_lt_iff_lt_mul (Int.lt_trans (speed d).1 (speed d).2)

theorem scan (d i : Nat) (t w : Int) :
    bit d i t w=true ↔ base d i t < w / W d ∨
      (w / W d=base d i t ∧ w % W d=1120 ∧
        clock d i t<base d i t*T d+bump d) := by
  rw [bit,decide_eq_true_eq]
  have h := plain d i t w
  have e := speed d
  split
  · rename_i l
    by_cases a : w / W d<base d i t
    · have u := Int.mul_le_mul_of_nonneg_right (show w/W d+1≤base d i t by omega) (show 0≤T d by omega)
      rw [Int.add_mul,Int.one_mul] at u
      have g : base d i t*T d≤clock d i t := by
        unfold base
        have b := Int.ediv_add_emod (clock d i t) (T d)
        have v := Int.emod_nonneg (clock d i t) (show T d≠0 by omega)
        rw [Int.mul_comm] at b
        omega
      omega
    by_cases k : w/W d=base d i t
    · rw [k] at h ⊢
      omega
    omega
  omega

end Edge

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
