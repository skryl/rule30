import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineSource

/-!
A nonhalting residue step updates both counters and multiplies the
inert factor. This argument does not predict the run length.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 1200
set_option maxHeartbeats 1500000

namespace Chain

namespace Spine
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)

open Two.Ray (Label Table)
variable {m F : Nat}

theorem action (u : Table m) (h : clean F) (c : Two.Ray.State m) (l : ¬Two.stopped u c) :
    (compile u).next (encode F c)=encode (7*F) (Two.step u c) := by
  obtain ⟨q,x,y⟩ := c
  rw [Machine.next,encode,raw,Two.step]
  simp only [compile,(Two.Residue.split q _).2]
  have r := lower h x y
  obtain ⟨tx,ty⟩ := residues h x y
  cases e : u q with
  | halt => exact False.elim (l e)
  | incX a =>
    simp only [order,lifted,Two.Residue.replace,encode,value,Two.Prime.incX]
    congr 1
    rw [Nat.mul_assoc 7 F, Nat.mul_left_comm F 2]
    unfold value at r
    omega
  | incY a =>
    simp only [order,lifted,Two.Residue.replace,encode,value,Two.Prime.incY]
    congr 1
    rw [Nat.mul_assoc 7 F,Nat.mul_left_comm F 3]
    unfold value at r
    omega
  | decX a b =>
    cases x with
    | zero =>
      rw [order,if_neg (fun k => tx.mp k rfl)]
      simp only [lifted,Two.Residue.replace,if_true,encode,value]
      congr 1
      rw [Nat.mul_assoc 7 F]
      unfold value at r
      omega
    | succ x =>
      rw [order,if_pos (tx.mpr (by omega))]
      simp only [lifted,Two.Residue.replace,if_neg (Nat.succ_ne_zero _),encode,Nat.add_sub_cancel,
        value,Two.Prime.incX]
      congr 1
      rw [Nat.mul_assoc 7 F,Nat.mul_left_comm F 2]
      unfold value at r
      rw [Two.Prime.incX,Nat.mul_left_comm F 2] at r
      omega
  | decY a b =>
    cases y with
    | zero =>
      rw [order,if_neg (fun k => ty.mp k rfl)]
      simp only [lifted,Two.Residue.replace,if_true,encode,value]
      congr 1
      rw [Nat.mul_assoc 7 F]
      unfold value at r
      omega
    | succ y =>
      rw [order,if_pos (ty.mpr (by omega))]
      simp only [lifted,Two.Residue.replace,if_neg (Nat.succ_ne_zero _),encode,Nat.add_sub_cancel,
        value,Two.Prime.incY]
      congr 1
      rw [Nat.mul_assoc 7 F,Nat.mul_left_comm F 3]
      unfold value at r
      rw [Two.Prime.incY,Nat.mul_left_comm F 3] at r
      omega

end Spine

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
