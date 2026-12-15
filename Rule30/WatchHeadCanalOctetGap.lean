import Rule30.WatchHeadCanalOctetGeneration

/-! The missing writer is the one at offset seven of frame i.
Raising a harmless input at offset six reduces its age deficit
from eight units to seven. -/
namespace Rule30.SparseTag.Octet
open Rotor.Front.Pair.Compass.Queue (launch formula aligned)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Tide.Duplex.Challenge (batch long)
set_option maxRecDepth 4500

def level (i : Nat) := 42*i+19
def stepSize (i : Nat) := 2^(level i)
def factor (z : Bool) : Nat := if z then 7 else 8
def start (n i : Nat) := rank n-8*stepSize i

variable (n i : Nat) (z : Bool) (l : i≤n)
include l

theorem difference : launch 0 (intact n)=launch 0 (defect n i z)+factor z*stepSize i := by
  have e (w : Bits) :
      digit (frame (some true)++w)=digit (hole z++w)+factor z*2^19 := by
    rw [concatenate,concatenate,show (hole z).length=(frame (some true)).length from rfl,
      show digit (frame (some true))=digit (hole z)+factor z*2^19 by cases z <;> decide]
    omega
  rw [formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,structureAt n i l,defect,
    concatenate (batch i),concatenate (batch i),e,long,stepSize,level,Nat.pow_add,
    show 42*i=3*(14*i) by omega,Nat.mul_left_comm (factor z),Nat.mul_add]
  omega

theorem corrected : launch 0 (defect n i z)+age n+factor z*stepSize i=rank n := by
  have e := arrival n
  rw [difference n i z l] at e
  rwa [Nat.add_right_comm]

theorem sizeFits : start n i+8*stepSize i=rank n := by
  have a := corrected n i false l
  unfold start
  rw [show factor false=8 from rfl] at a
  exact Nat.sub_add_cancel (by omega)

theorem shifted : launch 0 (defect n i z)+age n=start n i+z.toNat*stepSize i := by
  have e := corrected n i z l
  have h := sizeFits n i l
  cases z <;> simp only [factor,if_true,Bool.false_eq_true,if_false,show Bool.toNat false=0 from rfl,show Bool.toNat true=1 from rfl,
    Nat.zero_mul,Nat.one_mul] at * <;> omega

theorem alignedRank : 2^(level i+3+6)∣rank n := by
  apply Nat.dvd_trans _ (aligned _ _)
  apply Nat.pow_dvd_pow
  unfold address index size level;omega

end Rule30.SparseTag.Octet
