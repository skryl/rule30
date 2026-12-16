import Rule30.CopperLyreResult
import Rule30.ForwardLoomBobbinNonregular

/-! Two independent disjoint masks. Each operand chooses a station from its own length alone. -/
namespace Rule30.Copper.Loom
open Rotor.Front.Pair.Compass hiding bit base
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

def left (k : Nat) (z : Int) := decide (z=base k+10 ∨ z=base k+13)
def right (k : Nat) (z : Int) := decide (z=base k+11 ∨ z=base k+16)
def line (k m : Nat) : Row := fun z => bare z ^^ left k z ^^ right m z
def depth (i : Nat) := station (Depth.tree (2*i)).length
def field (i j : Nat) := line (depth i) (depth j)

def fires (x : Row) := ∃t,double (trace x 2) t
def inputs (x : Row) (k m : Nat) := ∀z<base (min k m)+43,x z=line k m z
def Pad (x : Row) (k : Nat) (a b : Bool) :=
  ∀z<base k+43,x z=(bare z ^^ (a && left k z) ^^ (b && right k z))

theorem nonoverlap (k m : Nat) (z : Int) : ¬(left k z=true ∧ right m z=true) := by
  simp only [left,right,base,decide_eq_true_eq];omega

theorem flank (i j : Nat) (z : Int)
    (h : z<base (min (depth i) (depth j))+10 ∨ base (max (depth i) (depth j))+16<z) :
    field i j z=bit (38+z) := by
  rw [field,line,left,right,decide_eq_false (by unfold base at *;omega),
    decide_eq_false (by unfold base at *;omega),Bool.xor_false,Bool.xor_false]
  rfl

theorem west (i j : Nat) (z : Int) (h : z≤0) : field i j z=bit (38+z) :=
  flank i j z (.inl (by unfold base;omega))

variable {x : Row} {k m : Nat} {a b : Bool}

theorem prepare (h : inputs x k m) :
    Pad x (min k m) (decide (k≤m)) (decide (m≤k)) := by
  intro z l
  rw [h z l]
  rcases Nat.lt_trichotomy k m with u|u|u
  · rw [Nat.min_eq_left (by omega),decide_eq_true (by omega),decide_eq_false
        (by omega),Bool.true_and,Bool.false_and,line,right,
        decide_eq_false (by unfold base at *;omega)]
  · subst m;simp [line]
  rw [Nat.min_eq_right (by omega),decide_eq_false (by omega),decide_eq_true
      (by omega),Bool.true_and,Bool.false_and,line,left,
      decide_eq_false (by unfold base at *;omega)]

def stamp (a b : Bool) :=
  0xc4e8ef7c8f07373290f2f9c42 ^^^ (if a then 2^67+2^70 else 0) ^^^
    (if b then 2^68+2^73 else 0)

theorem Pad.lower (h : Pad x k a b) : Base x (base k+10) 57 := by
  intro z l
  rw [h z (by omega),left,right,decide_eq_false (by omega),decide_eq_false (by omega)]
  simp only [Bool.and_false,Bool.xor_false,bare]
  exact same (by unfold base;omega)

set_option maxHeartbeats 2000000 in
private theorem packed : ∀a b : Bool,∀i : Fin 100,
    (stamp a b).testBit i.val=(bit (-10+↑i.val) ^^
      (a && decide (i.val=67 ∨ i.val=70)) ^^ (b && decide (i.val=68 ∨ i.val=73))) :=
  by decide +kernel

theorem Pad.packet (h : Pad x k a b) : Has x (base k-57) 100 (stamp a b) := by
  intro i l
  rw [h _ (by omega),bare,same (j:=-10+↑i) (by unfold base;omega),left,right]
  simp only [show base k-57+↑i=base k+10 ↔ i=67 by omega,
    show base k-57+↑i=base k+13 ↔ i=70 by omega,
    show base k-57+↑i=base k+11 ↔ i=68 by omega,
    show base k-57+↑i=base k+16 ↔ i=73 by omega]
  exact packed a b ⟨i,l⟩

end Rule30.Copper.Loom
