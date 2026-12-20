import Rule30.GridRevisitVisitQuadMux

/-!
An incoming count pays for one complete four-bit register operation per 8192 pulses. Two pulses are left at the last marked state. The loader fixes a 42-cell strip independently of the count and the terminal marker.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse
open Three (western East)
open PairRegister (Data)
open Ruler (frame)

def edge (h : Bool) : Trace := (history.reverse.drop 8) ++ history.reverse ++ Field.register h
def mount (y : Row) := Repeat.unscan (Dispatch.idle 8) (western y)
def date (m : Nat) := 98304*m+8
def count (m : Nat) := 8192*m+2
def input (x : Tape) (n : Nat) (y : Row) := ∀j<42,drop x n j=mount y j
def panel (x : Tape) (n : Nat) (y : Row) := ∀j<42,drop x n j=western y j

variable {x : Tape} {n m i : Nat} {y : Row} {h : Bool}

theorem spun (p : East y 0) (i : Nat) :
    fillTrace (Dispatch.idle 8) (fillTrace (stack i) (mount y))=western (frame y (12*i)) := by
  induction i with
  | zero =>
    rw [Ruler.origin]
    exact Repeat.packed _ _
  | succ i ih =>
    have z : Dispatch.idle 8 ++ history=shifted ++ Dispatch.idle 8 := rfl
    rw [Nat.mul_succ,Ruler.add,run12 (east p _),←ih,
      show stack (i+1)=history++stack i from rfl,fill_append,←fill_append,z,fill_append]

theorem border (a : Running x n 2 h) :
    trace (steps x 8) n 8=Dispatch.idle 8 ∧ Future (steps x 8) n (edge h) := by
  have g := a.pulses.future
  have u : Future x n ((Dispatch.idle 8).reverse++edge h) := by
    change Future x n ((stack 2).reverse++Field.register h)
    exact g.join a.mark.future
  exact Live.split u

theorem run (a : Running x n (count m) h) (p : East y 0) (s : input x n y) :
    panel (steps x (date m)) n (frame y (98304*m)) ∧
    Future (steps x (date m)) n (edge h) := by
  unfold count at a
  have t := border a.delay
  have z : trace (steps x (12*(8192*m))) n (12*(8192*m))=stack (8192*m) :=
    a.pulses.split.1
  have e : date m=12*(8192*m)+8 := by unfold date;omega
  rw [e,steps_add]
  refine ⟨?_,t.2⟩
  intro j l
  rw [Repeat.before,t.1,Repeat.before x,z]
  have u := fillLocalMany (fillLocalMany s (stack (8192*m))) (Dispatch.idle 8) j l
  rw [spun p,show 12*(8192*m)=98304*m by omega] at u
  exact u

theorem kept (a : Running x n (count m) h) (p : East y 0) (s : input x n y)
    (l : i≤m) : panel (steps x (date i)) n (frame y (98304*i)) := by
  have c : count m=count i+8192*(m-i) := by unfold count;omega
  rw [c] at a
  have b := a.pulses.split.1
  have d : count i=8192*i+2 := rfl
  rw [d] at b
  have u := b.split
  have e : date i=12*(8192*i)+8 := by unfold date;omega
  rw [e,steps_add]
  have z : trace (steps x (12*(8192*i))) n (12*(8192*i))=stack (8192*i) := u.1
  have f : Future (steps x (12*(8192*i))) n
      ((Dispatch.idle 8).reverse++((history.reverse.drop 8)++history.reverse)) := u.2.future
  have r : trace (steps (steps x (12*(8192*i))) 8) n 8=Dispatch.idle 8 := (Live.split f).1
  intro j l
  rw [Repeat.before,r,Repeat.before x,z]
  have w := fillLocalMany (fillLocalMany s (stack (8192*i))) (Dispatch.idle 8) j l
  rw [spun p,show 12*(8192*i)=98304*i by omega] at w
  exact w

end Quad.Pulse

end Rule30.Grid.Revisit.Visit
