import Rule30.BobbinTallyCenter

/-! The input page consists of a carry slot and n independent operands.
Replacing only their fourth cells gives any desired vote vector.
This operation keeps all previous and following slots intact. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Tally
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
set_option Elab.async false


def direct (c : Bool) : Digit := if c then 1 else 0
def zeroes (n : Nat) : Index := List.replicate n 0
def operands (r n : Nat) := sites r 1 (zeroes n)
def front (c : Bool) (a : Word) := direct c::a.map Gate.digit

def bank (r : Nat) : Word → Word → Word
  | x::a,y::b => Gate.cell r x y++bank r a b
  | _,_ => []

def input (r : Nat) (c : Bool) (a b : Word) := slot (direct c) (3*r)++bank r a b

theorem zeroNear (r n : Nat) : near r (zeroes n) := by
  intro i h
  rw [(List.mem_replicate.mp h).2]
  omega

theorem ready (r n : Nat) : clean (operands r n) := ordered (zeroNear _ _) _

theorem startLength (d : Digit) (r : Nat) : (slot d (3*r)).length=5*(r+3) := by
  rw [slotWidth]
  omega

theorem encoded (r : Nat) (c : Bool) (a : Word) :
    layer (front c a) (3*r)=input r c a a := by
  rw [front,layerCons,input]
  congr 1
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.map_cons,layerCons,Gate.atStart,ih,bank]

variable {u a b : Word} {r i : Nat}

theorem enroll (e : u.length=5*offset r i) (a : Word) :
    marked (u++bank r a a) (sites r i (zeroes a.length)) a := by
  induction a generalizing i u with
  | nil => trivial
  | cons x a ih =>
    have q : loc r i 0=u.length+Gate.first r := by rw [e,loc,Gate.first];omega
    change _ ∧ _
    constructor
    · change (u++bank r (x::a) (x::a))[loc r i 0]?=_
      rw [q,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,bank,
        List.getElem?_append_left (by rw [Gate.cellSize,Gate.first];omega),Gate.cell,
        Gate.first,List.getElem?_append_right (by rw [copies.length,show Y.length=5 from rfl];omega),
        copies.length,show Y.length=5 from rfl,Nat.add_sub_cancel_left]
      rfl
    rw [bank,←List.append_assoc]
    exact ih (i:=i+1) (by rw [List.length_append,e,Gate.cellSize,offsetNext];omega)

theorem replace (e : u.length=5*offset r i) (l : b.length=a.length) :
    patch (u++bank r a a) (sites r i (zeroes a.length)) b=u++bank r a b := by
  induction a generalizing i u b with
  | nil => cases b <;> first | rfl | contradiction
  | cons x a ih =>
    cases b with
    | nil => contradiction
    | cons y b =>
      have q : loc r i 0=u.length+Gate.first r := by rw [e,loc,Gate.first];omega
      change patch _ (loc r i 0::sites r (i+1) (zeroes a.length)) (y::b)=_
      rw [patch,q,List.set_append_right _ _ (by omega),Nat.add_sub_cancel_left,bank,
        List.set_append_left _ _ (by rw [Gate.cellSize,Gate.first];omega),Gate.adjust,
        ←List.append_assoc,bank,←List.append_assoc]
      exact ih (i:=i+1) (by rw [List.length_append,e,Gate.cellSize,offsetNext];omega)
        (Nat.succ.inj l)

theorem choices (r : Nat) (c : Bool) (l : b.length=a.length) :
    let u := layer (front c a) (3*r)
    let p := operands r a.length
    marked u p a ∧ patch u p b=input r c a b ∧ marked (input r c a b) p b := by
  have h : (slot (direct c) (3*r)).length=5*offset r 1 := by
    rw [startLength,offset,Nat.mul_one]
  have p := enroll h a
  have t := replace h l
  have v := changed (ordered (zeroNear r a.length) 1) p l
  rw [t] at v
  dsimp only
  rw [encoded]
  exact ⟨p,t,v⟩


end Rule30.ForwardLoom.Bobbin.Trit.Tally
