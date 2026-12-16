import Rule30.ForwardLoomB67ParityChannel

namespace Rule30.ForwardLoom.B67.Parity
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open Bobbin.Dispatch (parity)
set_option Elab.async false

def inside (m e : Nat) (w v : Word) :=
  code m w ++ (pair v ++ (code m w ++ Z (2*e)))

def load (m e : Nat) (w v : Word) := pair (inside m e w v) ++ [false]

def cargo (P : Word) (m e : Nat) (w v : Word) :=
  leaves P m false w ++ (v.flatMap (emit P) ++ (leaves P m (parity w) w ++ Z e))

theorem first (P : Word) (m e : Nat) (w v : Word) :
    (machine P).turn (false,load m e w v)=(true,inside m e w v ++ [false]) := by
  rw [load,halve,pair_thin,List.length_append,pair_length,List.length_singleton]
  exact Prod.ext (decide_eq_true (by omega)) rfl

theorem second (P : Word) (m e : Nat) (h : P.length=2*m) (w v : Word) :
    (machine P).turn (true,inside m e w v ++ [false])=(false,cargo P m e w v) := by
  have a := (channel P m h false w).1
  have b := (channel P m h (parity w) w).1
  rw [Bool.false_xor,Bool.not_false] at a
  rw [Bool.xor_self,Bool.not_false] at b
  change (machine P).walk true true (_ ++ [false])=_
  simp only [inside,List.append_assoc,Weave.Machine.append,a,b,pair_walk,run_zero]
  change (false,_ ++ (_ ++ (_ ++ (Z e ++ []))))=_
  rw [List.append_nil]
  rfl

theorem flow (P : Word) (m e : Nat) (h : P.length=2*m) (w v : Word) :
    (machine P).state (false,load m e w v) 2=(false,cargo P m e w v) := by
  change (machine P).turn ((machine P).turn (false,load m e w v)) = _
  rw [first,second P m e h]

theorem sizes (P : Word) (m : Nat) (h : P.length=2*m) (w : Word) :
    (leaves P m false w).length+cost m (parity w)=m*w.length ∧
    (leaves P m (parity w) w).length=m*w.length+cost m (parity w) := by
  have a := (channel P m h false w).2
  have b := (channel P m h (parity w) w).2
  rw [Bool.false_xor] at a
  rw [Bool.xor_self] at b
  simp only [show cost m false=0 by rfl,Nat.add_zero] at a b
  exact ⟨a,b⟩

theorem cargo_length (P : Word) (m e : Nat) (h : P.length=2*m) (w v : Word) :
    (cargo P m e w v).length=2*(m*w.length)+(v.flatMap (emit P)).length+e := by
  obtain ⟨a,b⟩ := sizes P m h w
  simp only [cargo,List.length_append,Z_length]
  omega

end Rule30.ForwardLoom.B67.Parity
