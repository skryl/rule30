import Rule30.CompassSealScanRows

/-!
Compute the initial residue by a forward base-64 scan. The
phase alternates because 64 is −1 modulo thirteen. All other
operations on the unread indices use only their low bits or
check against fixed constants.
-/
namespace Rule30.Rotor.Front.Pair.Compass.SealScan

open Pulse (Word)
open Plan (Target)
open Bell (sign)

def total (r : Fin 13) (o : Bool) (n : Nat) : Fin 13 :=
  if n=0 then r else
    total (residue (r.val+sign o*(n%64))) (!o) (n/64)
termination_by n
decreasing_by omega

theorem sum (r : Fin 13) (o : Bool) (n : Nat) :
    (total r o n).val=(r.val+sign o*n)%13 := by
  induction n using Nat.strongRecOn generalizing r o with
  | ind n ih =>
    rw [total]
    split
    · rename_i e
      rw [e,Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt r.isLt]
    rw [ih _ (by omega)]
    dsimp only [residue]
    rw [Nat.mod_add_mod]
    cases o <;> simp [sign] <;> omega

theorem modulus (n : Nat) : total 0 false n=residue n := by
  apply Fin.ext
  rw [sum]
  simp [residue,sign]

theorem stream (p : Target) (n : Nat) :
    tape p n=read p (Bell.phase p 0) false (total 0 false n) n := by
  rw [modulus]; rfl

end Rule30.Rotor.Front.Pair.Compass.SealScan
