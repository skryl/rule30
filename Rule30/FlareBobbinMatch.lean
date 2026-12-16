import Rule30.FlareBobbinRun
import Rule30.ForwardLoomBobbinRelay

/-! Read two independent lengths separated by a blank block. Padding this phase-aligned source does not change Bobbin exhaustion. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Match
open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open ForwardLoom.Bobbin.Machine (Wire)
open Pulse (Word)
open Center.Reverse (word)
open Center (word_bit)
open Fast (Clock Top)
open Port (Rest)
open Resend (opened)
open Resend.Train (packet)
set_option Elab.async false
variable {i j k t r n : Nat} {x : Row} {a : Int} {w : Word} {u v : Bool}

open ForwardLoom.Bobbin.Fifo.Depth (tree blocks)
def gap : Word := [false,false,false,false,false]
def tape (s t : Word) := blocks s ++ (gap ++ blocks t)
def operand (i : Nat) := tree (2*i)
def input (i j : Nat) := tape (operand i) (operand j)

/-- Count 5-bit groups before and after the first blank group.
There is no test of either tree or its depth. -/
def lengths : Word → Nat × Nat
  | b::c::d::e::f::w =>
      if b || c || d || e || f then
        let p := lengths w
        (p.1+1,p.2)
      else (0,w.length/5)
  | _ => (0,0)

theorem width (w : Word) : (blocks w).length=5*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [blocks,List.flatMap_cons,←blocks,List.length_append,ih,List.length_cons]
    cases b <;> simp [ForwardLoom.Bobbin.B,ForwardLoom.Bobbin.P] <;> omega

theorem count (s t : Word) : lengths (tape s t)=(s.length,t.length) := by
  induction s with
  | nil =>
    change (0,(blocks t).length/5)=(0,t.length)
    rw [width];congr 1;omega
  | cons b s ih =>
    have v : lengths (tape (b::s) t) =
        ((lengths (tape s t)).1+1,(lengths (tape s t)).2) := by cases b <;> rfl
    rw [v,ih];rfl

theorem idle (s t : Word) :
    scan 0 (tape s t)=scan 0 (blocks s ++ blocks t) := by
  rw [tape,ForwardLoom.Bobbin.Fifo.scan.append,
    ForwardLoom.Bobbin.Fifo.scan.append 0 (blocks s) (blocks t),
    ForwardLoom.Bobbin.Fifo.Depth.readBlocks]
  rfl

theorem outcome (i j : Nat) :
    Halts CTS.next CTS.halted (CTS.initial ForwardLoom.Bobbin.source (input i j)) ↔ i=j := by
  change ForwardLoom.Bobbin.Fifo.Depth.stops (tape (tree (2*i)) (tree (2*j))) ↔ _
  rw [←ForwardLoom.Bobbin.Fifo.Depth.eqRaw]
  unfold ForwardLoom.Bobbin.Fifo.Depth.stops
  rw [ForwardLoom.Bobbin.Fifo.halt,ForwardLoom.Bobbin.Fifo.halt,idle]

private theorem increase (s : Word) :
    (ForwardLoom.Bobbin.Fifo.Depth.lift s).length =
      s.length+5*s.count true := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [ForwardLoom.Bobbin.Fifo.Depth.lift,List.flatMap_cons,
      ←ForwardLoom.Bobbin.Fifo.Depth.lift,List.length_append,ih,List.length_cons]
    cases b <;> simp [List.count_cons,ForwardLoom.Bobbin.Fifo.Depth.liftOne] <;> omega

private theorem multiply (s : Word) :
    (ForwardLoom.Bobbin.Fifo.Depth.lift s).count true=5*s.count true := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [ForwardLoom.Bobbin.Fifo.Depth.lift,List.flatMap_cons,
      ←ForwardLoom.Bobbin.Fifo.Depth.lift,List.count_append,ih]
    cases b <;> simp [List.count_cons,ForwardLoom.Bobbin.Fifo.Depth.liftOne] <;> omega

theorem size (i : Nat) : (tree i).length+1=5^(i+1) ∧ (tree i).count true=4*5^i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    rw [tree,increase,multiply,ih.2,Nat.pow_succ,Nat.pow_succ]
    rw [Nat.pow_succ] at ih
    omega

theorem different : (operand i).length=(operand j).length ↔ i=j := by
  constructor
  · intro h
    have a := (size (2*i)).1
    have b := (size (2*j)).1
    unfold operand at h
    have q : 5^(2*i+1)=5^(2*j+1) := by omega
    rcases Nat.lt_trichotomy i j with l|l|l
    · have z := Nat.pow_le_pow_right (show 0<5 by decide) (show 2*i+1+1≤2*j+1 by omega)
      rw [Nat.pow_succ] at z
      have c := Nat.pow_pos (show 0<5 by decide) (n:=2*i+1)
      omega
    · exact l
    have z := Nat.pow_le_pow_right (show 0<5 by decide) (show 2*j+1+1≤2*i+1 by omega)
    rw [Nat.pow_succ] at z
    have c := Nat.pow_pos (show 0<5 by decide) (n:=2*j+1)
    omega
  rintro rfl
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Match
