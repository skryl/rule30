import Rule30.CopperGuardBobbinWindow

/-!
The alarm cannot precede genuine exhaustion. In fact the last
emptying command finishes strictly between the participating
contact and the first detector hit.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

open GuardThread (Rail)

theorem budget (m : Nat) : 2^finish (N m)≤D m := by
  have g := (delay m).2
  have a : origin (N m)<2^finish (N m) := by
    apply Nat.lt_of_lt_of_le (upper 0 _)
    rw [load.length,zeros,List.length_replicate]
    exact Nat.pow_le_pow_right (by decide) (by unfold finish K;omega)
  have b : 2^finish (N m)*2≤target (N m) := by
    have u := lower (K (N m)) (zeros (N m))
    rw [zeros,List.length_replicate,Nat.pow_succ] at u
    exact u
  unfold D wait
  omega

theorem amin (m : Nat) : 5*T m<(rig m).due := by
  change 5*T m<GuardCompact.due (T m)
  unfold GuardCompact.due GuardCompact.links GuardCompact.bound
  omega

theorem beforeAlarm (w : Word) (h : true∉w) :
    tickAt w (finish (N w.length))<(rig w.length).due := by
  let j := finish (N w.length)
  have g := absolute w j (early w j (Nat.le_refl _))
  have e : tape w j=[] := (timing w j).mpr ⟨h,Nat.le_refl _⟩
  rw [e] at g
  change age 0 (code w)+stamp w j=2^j*5 at g
  have a : stamp w j≤5*D w.length := by
    have z : 2^j≤D w.length := budget _
    omega
  refine Nat.lt_of_le_of_lt ?_ (amin w.length)
  change (rig w.length).stride*stamp w j≤5*(rig w.length).socket.tick
  rw [Rail.date,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ a

theorem exhaustedAt (w : Word) (h : true∉w) :
    let m := w.length
    let j := finish (N m)
    Reads w j j [] ∧ T m<tickAt w j ∧ tickAt w j<(rig m).due ∧
      Watched.Control.First (row w) (rig m).due := by
  let j := finish (N w.length)
  have g := early w j (Nat.le_refl _)
  refine ⟨(parsed w _ g _ _).mpr ⟨rfl,((timing w j).mpr ⟨h,Nat.le_refl _⟩).symm⟩,
    Nat.lt_trans (during w h).2 (earlier w g ?_),beforeAlarm w h,report w h⟩
  have := delay w.length
  unfold S finish
  omega

end Rule30.Copper.GuardBobbin
