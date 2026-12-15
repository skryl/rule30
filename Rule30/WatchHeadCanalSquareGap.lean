import Rule30.WatchHeadCanalSquareShift

/-! A common step for both rank gaps and its low digits. -/
namespace Rule30.SparseTag.Square
open Rotor.Front.Pair.Compass.Queue (launch formula aligned)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Tide.Duplex.Challenge (batch long)
set_option maxRecDepth 4500

open Octet (hole factor)
def level (n i : Nat) := 3*(earlier n i).length+19
def stepSize (n i : Nat) := digit (defect n i true)-digit (defect n i false)
def start (n i : Nat) := rank n-8*stepSize n i

variable (n i : Nat) (z : Bool) (l : i≤n)
include l

theorem expandGap : ∃r,
    stepSize n i=2^(level n i)+2^(level n i+23)*r ∧
    ∀b,launch 0 (intact n)=launch 0 (defect n i b)+factor b*stepSize n i := by
  obtain ⟨r,h⟩ := later n i
  let d := 2^(level n i)+2^(level n i+23)*r
  have a (b : Bool) : digit (intact n)=digit (defect n i b)+factor b*d := by
    have e : digit (frame (some true))=digit (hole b)+factor b*2^19 := by
      cases b <;> decide
    have g : d=2^(3*(earlier n i).length)*(2^19+2^42*r) := by
      unfold d level
      rw [Nat.pow_add,show 3*(earlier n i).length+19+23=3*(earlier n i).length+42 by omega,
        Nat.pow_add,Nat.mul_add,Nat.mul_assoc]
    rw [firstFull n i l,firstShort,concatenate,concatenate,concatenate,concatenate,
      show (hole b).length=14 from rfl,show (frame (some true)).length=14 from rfl,
      e,(h b).2,g,Nat.mul_left_comm (factor b) (2^(3*(earlier n i).length)),
      Nat.mul_add (factor b),Nat.mul_left_comm (factor b) (2^42),
      Nat.mul_add (2^42),show 3*14=42 from rfl,Nat.add_assoc (digit (earlier n i)),
      ←Nat.mul_add (2^(3*(earlier n i).length))]
    apply congrArg (fun u => digit (earlier n i)+2^(3*(earlier n i).length)*u)
    omega
  have q : stepSize n i=d := by
    have b := a false
    have c := a true
    rw [show factor false=8 from rfl] at b
    rw [show factor true=7 from rfl] at c
    unfold stepSize;omega
  refine ⟨r,q,fun b => ?_⟩
  rw [q,formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,a b]
  omega

theorem difference : launch 0 (intact n)=launch 0 (defect n i z)+factor z*stepSize n i :=
  let ⟨_,_,u⟩ := expandGap n i l
  u z

theorem corrected : launch 0 (defect n i z)+age n+factor z*stepSize n i=rank n := by
  have e := arrival n
  rw [difference n i z l] at e
  rwa [Nat.add_right_comm]

theorem sizeFits : start n i+8*stepSize n i=rank n := by
  have a := corrected n i false l
  unfold start
  rw [show factor false=8 from rfl] at a
  exact Nat.sub_add_cancel (by omega)

theorem shifted : launch 0 (defect n i z)+age n=start n i+z.toNat*stepSize n i := by
  have e := corrected n i z l
  have h := sizeFits n i l
  cases z <;> simp only [factor,if_true,Bool.false_eq_true,if_false,show Bool.toNat false=0 from rfl,show Bool.toNat true=1 from rfl,
    Nat.zero_mul,Nat.one_mul] at * <;> omega

theorem earlierBound : (earlier n i).length+14≤size n := by
  have a := length n
  rw [firstFull n i l,List.length_append,List.length_append,
    show (frame (some true)).length=14 from rfl] at a
  omega

theorem alignedRank : 2^(level n i+3+6)∣rank n := by
  apply Nat.dvd_trans _ (aligned _ _)
  apply Nat.pow_dvd_pow
  have e := earlierBound n i l
  simp only [address,index,level];omega

end Rule30.SparseTag.Square
