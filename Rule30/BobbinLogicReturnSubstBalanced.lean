import Rule30.BobbinLogicReturnSubstRampClock
import Rule30.BobbinLogicReturnSubstExact

/-! A singular binary substitution that actually decodes. Each
letter uses one zero and two twos, so all information is in their
order. The same short phase history strips a layer at every depth. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp
open Action (rep)
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def tile (b : Bool) : Word :=
  if b then [true,true,false] else [false,true,true]

def layer (w : Word) := w.flatMap tile

def nested : Nat → Word → Word
  | 0,w => w
  | n+1,w => layer (nested n w)

theorem populations (w : Word) :
    (layer w).count false=w.length ∧ (layer w).count true=2*w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons i w ih =>
    rw [layer,List.flatMap_cons,←layer]
    cases i <;> simp [tile,List.count_cons,ih] <;> omega

theorem span_layer (w : Word) : (layer w).length=3*w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [layer,List.flatMap_cons,←layer,List.length_append,ih,List.length_cons,
      show (tile i).length=3 by cases i <;> rfl]
    omega

theorem span_nested (n : Nat) (w : Word) : (nested n w).length=3^n*w.length := by
  induction n with
  | zero => rw [nested,Nat.pow_zero,Nat.one_mul]
  | succ n ih => rw [nested,span_layer,ih,Nat.pow_succ',Nat.mul_assoc]

theorem tileRead {k : Nat} (e : k%5=2) (i : Bool) :
    Sends (path k 2) (binary (tile i)) (path k 2) (binary [i]) := by
  have h := reading k 2 (tile i)
  have t : k%5=2%5 := e
  rw [accumulated_eq t,readout_eq t,show accumulated 2 2 (tile i)=2 by cases i <;> decide,
    show readout 2 2 (tile i)=binary [i] by cases i <;> decide] at h
  exact h

theorem peel {k : Nat} (e : k%5=2) (w : Word) :
    Sends (path k 2) (binary (layer w)) (path k 2) (binary w) := by
  induction w with
  | nil => exact Sends.empty _
  | cons i w ih =>
    rw [layer,List.flatMap_cons,←layer,binary,append]
    rw [binary,show i::w=[i] ++ w from rfl,append]
    exact (tileRead e i).join ih

theorem decoder {k : Nat} (e : k%5=2) :
    Decoder (path k 2) [0] [2] (tile false) (tile true) := by
  intro w
  have d : replace (tile false) (tile true) w=layer w := by
    rw [replace,layer,show (fun i : Bool => if i then tile true else tile false)=tile by
      funext i;cases i <;> rfl]
  rw [d]
  exact (peel e w).2

theorem many {k : Nat} (e : k%5=2) (n : Nat) (w : Word) :
    Sends (rep (path k 2) n) (binary (nested n w)) (rep (path k 2) n) (binary w) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact (peel e (nested n w)).thenRun ih

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp
