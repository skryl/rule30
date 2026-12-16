import Rule30.ForwardLoomB67ParityFlow

namespace Rule30.ForwardLoom.B67.Parity
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open Bobbin.Dispatch (parity)
set_option Elab.async false

/-! Choose a high in the latter half of the payload. Shifting the
sampling point by m moves every such high into the zero guard. -/

structure Pulse (P : Word) (m j : Nat) : Prop where
  len : P.length=2*m
  high : m≤j
  hit : P[j]?=some true

theorem Pulse.lt {P : Word} {m j : Nat} (p : Pulse P m j) : j<2*m := by
  obtain ⟨g,_⟩ := List.getElem?_eq_some_iff.mp p.hit
  rwa [←p.len]

def slot (D m a : Nat) (b : Bool) : Word :=
  if b then Z a ++ [true] ++ Z (D-a-2*m) else Z D

def tile (D m a : Nat) (v : Word) := v.flatMap (slot D m a)

theorem slot_live (P : Word) (D m a : Nat) :
    (slot D m a true).flatMap (emit P)=Z a ++ (P ++ Z (D-a-2*m)) := by
  simp only [slot,ite_true,List.flatMap_append,List.flatMap_singleton,Z,emit_zeros,
    List.append_assoc]
  rfl

theorem slot_quiet (P : Word) (D m a : Nat) :
    (slot D m a false).flatMap (emit P)=Z D := emit_zeros _ _

variable {P : Word} {D m j a : Nat}

theorem slot_width (h : P.length=2*m) (e : a+3*m≤D) (b : Bool) :
    ((slot D m a b).flatMap (emit P)).length=D := by
  cases b
  · rw [slot_quiet,Z_length]
  rw [slot_live,List.length_append,Z_length,List.length_append,Z_length,h]
  omega

theorem displacement (p : Pulse P m j) (e : a+3*m≤D) (q : Bool) :
    a+j+cost m q<D := by
  have lt := p.lt
  cases q <;> simp [cost] <;> omega

theorem aperture (p : Pulse P m j) (e : a+3*m≤D) (q b : Bool) :
    ((slot D m a b).flatMap (emit P))[a+j+cost m q]?=some ((!q) && b) := by
  have lt := p.lt
  have g := p.high
  have l := p.len
  have d := displacement p e q
  cases b
  · rw [slot_quiet,Z,List.getElem?_replicate_of_lt d,Bool.and_false]
  rw [slot_live,List.getElem?_append_right (by rw [Z_length];omega),Z_length,
    show a+j+cost m q-a=j+cost m q by omega]
  cases q
  · rw [show cost m false=0 by rfl,Nat.add_zero,List.getElem?_append_left (by omega)]
    exact p.hit
  rw [show cost m true=m by rfl,List.getElem?_append_right (by omega),Z,
    List.getElem?_replicate_of_lt (by omega)]
  rfl

theorem tile_width (h : P.length=2*m) (e : a+3*m≤D) (v : Word) :
    ((tile D m a v).flatMap (emit P)).length=D*v.length := by
  induction v with
  | nil => simp [tile]
  | cons b v ih =>
    rw [tile,List.flatMap_cons,←tile,List.flatMap_append,List.length_append,
      slot_width h e,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

def choose (q : Bool) (v : Word) := if q then Z v.length else v

theorem choose_length (q : Bool) (v : Word) : (choose q v).length=v.length := by
  cases q <;> simp [choose]

theorem choose_cons (q b : Bool) (v : Word) :
    choose q (b::v)=((!q) && b)::choose q v := by
  cases q <;> simp [choose,Z,List.replicate_succ]

theorem sample (p : Pulse P m j) (e : a+3*m≤D) (q : Bool) (v : Word)
    (i : Nat) (g : i<v.length) :
    ((tile D m a v).flatMap (emit P))[D*i+(a+j+cost m q)]?=(choose q v)[i]? := by
  induction v generalizing i with
  | nil => simp at g
  | cons b v ih =>
    rw [tile,List.flatMap_cons,←tile,List.flatMap_append,choose_cons]
    have w := slot_width p.len e b
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left
        (by rw [w];exact displacement p e q),aperture p e];rfl
    | succ i =>
      rw [Nat.mul_succ,List.getElem?_append_right (by omega),w,
        show D*i+D+(a+j+cost m q)-D=D*i+(a+j+cost m q) by omega,
        List.getElem?_cons_succ,ih i (Nat.lt_of_succ_lt_succ g)]

end Rule30.ForwardLoom.B67.Parity
