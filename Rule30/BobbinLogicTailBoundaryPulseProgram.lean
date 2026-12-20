import Rule30.BobbinLogicTailBoundaryPulseNand

/-! An arbitrary finite sequence of NAND instructions. The installer
uses only the new operands. The initial accumulator is an independent
single site. Every later accumulator is itself a raw command site. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Field.Pair.BoundaryPulse.Nand
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x s : Tape} {n : Nat} {a : Bool}

def blank : Tape := fun _ => false

def program : List Bool → Tape
  | [] => blank
  | b::bs => slot b (program bs)

def evaluate (a : Bool) (w : List Bool) := w.foldl result a
def beginAt (a : Bool) (w : List Bool) := Machine.Fixed.supply 0 a (cap (program w))
def date (k : Nat) := 42+1063*k
def ray (k : Nat) := 76+1599*k
def size (w : List Bool) := ray w.length+1
def board (a : Bool) (w : List Bool) := Rec.concat (beginAt a w) (size w) blank

theorem outside (a : Bool) (w : List Bool) : drop (board a w) (size w)=blank :=
  Rec.tail _ _ _

theorem independent (a : Bool) (w : List Bool) (j : Nat) :
    board a w j=if j=9 then a else board false w j := by
  have e : ∀a : Bool,∀j : Fin 16,(Field.head a).testBit j.val=
      if j.val=9 then a else (Field.head false).testBit j.val := by decide +kernel
  unfold board beginAt Machine.Fixed.supply
  by_cases l : j<16
  · have m : j<size w := by unfold size ray;omega
    simp only [Rec.concat,if_pos m,if_pos l]
    exact e a ⟨j,l⟩
  simp only [Rec.concat,if_neg (by omega : j≠9),if_neg l]

theorem resume (u v : List Bool) (hn : 2≤n) (h : Ready x n a (program (u++v))) :
    Ready (steps x (1063*u.length)) (n+1599*u.length) (evaluate a u) (program v) := by
  induction u generalizing x n a with
  | nil => exact h
  | cons b u ih =>
    rw [List.cons_append,program] at h
    have z := ih (by omega) (step hn h).2.2.2
    rw [←steps_add,Nat.add_assoc] at z
    rw [List.length_cons,show 1063*(u.length+1)=1063+1063*u.length by omega,
      show 1599*(u.length+1)=1599+1599*u.length by omega]
    exact z

theorem ready (a : Bool) (u v : List Bool) :
    Ready (steps (beginAt a (u++v)) (date u.length)) (ray u.length)
      (evaluate a u) (program v) := by
  obtain ⟨f,d⟩ := Machine.Fixed.start 0 a (cap (program (u++v)))
  have h := write (a:=a) (by decide) f.mark d
  rw [beginAt,date,steps_add]
  exact resume u v (by decide) h

private theorem crop (a : Bool) (w : List Bool) (t j : Nat) (l : j<size w) :
    steps (board a w) t j=steps (beginAt a w) t j := by
  induction t generalizing j with
  | zero => exact if_pos l
  | succ t ih =>
    match j with
    | 0 => exact ih _ l
    | 1 => rw [steps,steps,push,push,ih _ l,ih 0 (by omega)]
    | j+2 => rw [steps,steps,push,push,ih _ l,ih (j+1) (by omega),ih j (by omega)]

theorem raw (a : Bool) (u v : List Bool) :
    Rule30.run (row (board a (u++v))) (42+1063*u.length) (-34-536*(u.length:Int))=
      evaluate a u := by
  have e : atTime (board a (u++v)) (date u.length) (ray u.length)=evaluate a u := by
    rw [run_eq,crop _ _ _ _ (by rw [size,List.length_append];unfold ray;omega)]
    exact (ready a u v).bit
  simp only [atTime,Cascade.frame,Int.zero_add,date,ray] at e
  rw [show (↑(42+1063*u.length:Nat)-↑(76+1599*u.length:Nat):Int)= -34-536*↑u.length by omega] at e
  exact e

theorem operand (a b : Bool) (u v : List Bool) :
    Rule30.run (row (board a (u++b::v))) (461+1063*u.length) (-252-536*(u.length:Int))=
      (!b) := by
  have e : atTime (board a (u++b::v)) (date u.length+419) (ray u.length+637)=(!b) := by
    rw [run_eq,crop _ _ _ _ (by rw [size,List.length_append,List.length_cons];unfold ray;omega),
      steps_add]
    exact (step (by unfold ray;omega) (ready a u (b::v))).2.2.1
  simp only [atTime,Cascade.frame,Int.zero_add,date,ray] at e
  rw [show 42+1063*u.length+419=461+1063*u.length by omega,
    show (↑(461+1063*u.length:Nat)-↑(76+1599*u.length+637:Nat):Int)=
      -252-536*↑u.length by omega] at e
  exact e

end Field.Pair.BoundaryPulse.Nand

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
