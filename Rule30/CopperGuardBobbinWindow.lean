import Rule30.CopperGuardBobbinOrbit

/-!
The participating zero is a real generated launch. Contact
occurs before its second successor. The source subsequently
drains before the physical alarm is raised.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

open GuardThread (Rail)

theorem zeroPop (j : Nat) (u : Word) : age j (false::u)+2^j*3=age (j+1) u := by
  rw [age,body,Bool.toNat_false,age,←Nat.mul_add,Nat.pow_succ,Nat.mul_assoc]
  congr 1;omega

variable (w : Word) (h : true∉w)
include h

theorem generated : tape w (S w.length)=zeros (N w.length) := by
  have e := allZeros (front w.length) (tail w.length) w h
  rw [length] at e
  exact e

theorem popTime (i : Nat) (l : i<N w.length) :
    stamp w (S w.length+i+1)=stamp w (S w.length+i)+2^(S w.length+i)*3 := by
  let k := S w.length
  let v := zeros (N w.length-(i+1))
  have a := drops _ _ _ (generated w h) i
  have b := drops _ _ _ (generated w h) (i+1)
  rw [show N w.length-i=N w.length-(i+1)+1 by omega,
    show zeros (N w.length-(i+1)+1)=false::v from List.replicate_succ] at a
  have f := absolute w (k+i) (early w _ (by unfold k S finish;omega))
  have g := absolute w (k+i+1) (early w _ (by unfold k S finish;omega))
  change tape w (k+i)=false::v at a
  change tape w (k+i+1)=v at b
  rw [a] at f
  rw [b,←zeroPop,←f,Nat.add_assoc (age 0 (code w))] at g
  exact Nat.add_left_cancel g

theorem launch : stamp w (S w.length)=wait w.length := by
  have f := absolute w (S w.length) (early w _ (by unfold S finish;omega))
  rw [generated _ h,computed,(restricted w).2.mpr h,Nat.mul_zero,Nat.add_zero] at f
  change origin (N w.length)+_=target (N w.length) at f
  unfold wait;omega

theorem arrives : tickAt w (S w.length)+lag w.length=T w.length := by
  change (rig w.length).stride*stamp w (S w.length)+_=_
  rw [lag,←Nat.mul_add,launch _ h,T,(rig w.length).date]
  rfl

theorem during :
    tickAt w (S w.length)≤T w.length ∧ T w.length<tickAt w (S w.length+2) := by
  have u := (delay w.length).2
  have l : (plan w.length).t<cycle (S w.length) := (accepted w.length).2.2.1
  rw [cycle,Nat.pow_succ] at l
  rw [←arrives w h]
  refine ⟨Nat.le_add_right _ _,?_⟩
  change (rig w.length).stride*stamp w (S w.length)+_<
    (rig w.length).stride*stamp w (S w.length+2)
  rw [lag,←Nat.mul_add]
  apply Nat.mul_lt_mul_of_pos_left _ (rig w.length).positive
  rw [popTime _ h 1 (by omega),popTime _ h 0 (by omega),Nat.pow_succ,Nat.add_zero]
  omega

theorem carried :
    (rig w.length).sample (code w) (S w.length) (lag w.length)=false :=
  ((rig w.length).contact (code w) _ (arrives w h)).trans (low w h)

theorem retained :
    let r := rig w.length
    let t := tickAt w (S w.length)
    let x := run (row w) t
    let u := r.emitter r.K t
    Rightmost (run (Copper.flip x u) (lag w.length)) (r.scene (code w)) r.origin :=
  (rig w.length).retained (code w) (lag w.length) (arrives w h)

end Rule30.Copper.GuardBobbin
