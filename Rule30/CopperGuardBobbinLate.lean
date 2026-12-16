import Rule30.CopperGuardBobbinSimulation

/-!
On every live alternative the identical generated zero head at
command S comes after the would-be alarm. Timing separates the
branches. The command-S value alone does not.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

open GuardThread (Rail)

theorem printLength (v : Word) : (printed v).length=v.length+4*v.count true := by
  induction v with
  | nil => rfl
  | cons b w ih =>
    rw [printed,List.flatMap_cons,List.length_append,←printed,ih,List.length_cons]
    cases b <;> simp [X,List.count_cons] <;> omega

theorem many (w : Word) : (blocks w).count true=5*w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [blocks,List.flatMap_cons,←blocks,List.count_append,ih]
    cases b <;> simp [five,List.count_cons] <;> omega

theorem sizeAt (w : Word) :
    (tape w (S w.length)).length=N w.length+20*w.count true := by
  rw [sent,printLength,extent,length]
  simp only [records,pad,List.count_append,many,List.count_eq_zero.mpr (noHigh _)]
  omega

theorem startSize (w : Word) :
    age 0 (code w)<2^finish (N w.length) := by
  apply Nat.lt_of_lt_of_le (upper 0 _)
  rw [widthRaw]
  have := delay w.length
  exact Nat.pow_le_pow_right (by decide) (by unfold finish K;omega)

theorem spare (m : Nat) : D m<12*2^finish (N m) := by
  have g := upper (K (N m)) (zeros (N m))
  rw [zeros,List.length_replicate,Nat.pow_add _ _ 3,show 2^3=8 from rfl] at g
  change target (N m)<2^finish (N m)*8 at g
  have l : (plan m).t<cycle (S m) := (accepted m).2.2.1
  have a : 2^S m≤2^finish (N m) := Nat.pow_le_pow_right (by decide) (by unfold S finish;omega)
  rw [cycle,Nat.pow_succ] at l
  unfold D wait
  omega

theorem late (w : Word) (h : true∈w) :
    3000*D w.length<stamp w (S w.length) := by
  let b := 2^finish (N w.length)
  have g := absolute w (S w.length) (early w _ (by unfold S finish;omega))
  have f := lower (S w.length) (tape w (S w.length))
  rw [sizeAt] at f
  have a : b*2097152≤2^(S w.length+(N w.length+20*w.count true)+1) := by
    have u : 0<w.count true := List.count_pos_iff.mpr h
    unfold b
    rw [show 2097152=2^21 from rfl,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold finish S;omega)
  have l : age 0 (code w)<b := startSize w
  have e : D w.length<12*b := spare _
  omega

theorem postponed (w : Word) (h : true∈w) :
    (rig w.length).due<tickAt w (S w.length) := by
  have a := Nat.mul_lt_mul_of_pos_left (late w h) (rig w.length).positive
  rw [Nat.mul_left_comm] at a
  have g : 3000*T w.length<tickAt w (S w.length) := by
    rw [T,Rail.date]
    exact a
  have u := GuardCompact.distance (T w.length)
  have t : 0<T w.length := by
    rw [T,Rail.date]
    exact Nat.mul_pos (rig w.length).positive (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (budget _))
  change GuardCompact.due (T w.length)<_
  omega

end Rule30.Copper.GuardBobbin
