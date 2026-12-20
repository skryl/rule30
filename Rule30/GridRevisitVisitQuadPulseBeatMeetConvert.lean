import Rule30.GridRevisitVisitQuadPulseBeatMeetReset

/-!
The balanced recoder leaves an arbitrary pulse count unchanged, irrespective of marker polarity. The following payload is restored at a fixed date independent of the count.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Reset
open Ruler (frame)
open Three (western)
open Twin.Stage

def setup (s : Tape) := prefixTape route (reserve 20 s)
def Stored (x : Row) (w i : Nat) := Shows x w ((stack i).reverse++fence)

variable {x s : Tape} {n i : Nat} {b : Bool}

theorem convert (hn : 2≤n) (h : Running x n i b) (d : drop x n=setup s) :
    Future (steps x 240) (n+354) ((stack i).reverse++fence) ∧
    drop (steps x 240) (n+354)=s := by
  have t : drop (steps x (12*i)) n=prefixTape route (fillTrace (stack i) (reserve 20 s)) := by
    rw [Repeat.before,show trace _ _ _=_ from h.pulses,d]
    exact shiftStock _ _ _
  obtain ⟨g,y⟩ := packet (recode b) hn h.mark t
  have p : Distance x (n+Field.width route) (20+i) := by
    rw [Distance,Nat.add_comm 20 i,Nat.mul_add,steps_add,Nat.add_comm (12*i),
      Profile.join,reverse_cancel,show trace _ _ _=_ from g,Field.across h.pulses t,
      Nat.add_comm i 20,append_train]
  rw [show Field.width route=354 by rfl] at p y
  obtain ⟨q,u⟩ := p.split
  refine ⟨u.future.join ?_,?_⟩
  · rw [List.length_reverse,stack,train_size,←steps_add,Nat.add_comm]
    rw [←steps_add] at y
    exact y.future
  have e : drop x (n+354)=reserve 20 s := Field.endStock (w:=route) d
  have f : trace (steps x 240) (n+354) 240=stack 20 := q
  rw [Repeat.before,f,e,reserve,Repeat.packed]

def chain (m : Nat) (s : Tape) := Charge.bank (8*m) (setup s)
def ticks (m : Nat) := 96*(8*m)+240
def span (m : Nat) := 152*(8*m)+354

theorem issue {m : Nat} (hn : 2≤n) (h : Mark x n (Field.register (!b)))
    (d : drop x n=chain m s) :
    Future (steps x (ticks m)) (n+span m) ((stack (8*(if b then m else 0))).reverse++fence) ∧
    drop (steps x (ticks m)) (n+span m)=s := by
  obtain ⟨q,r⟩ := Charge.balance (j:=8*m) (s:=setup s) hn ⟨rfl,h⟩ d
  rw [show (if (!b) then 0 else 8*m)=8*(if b then m else 0) by cases b <;> rfl] at q
  rw [ticks,span,steps_add,←Nat.add_assoc]
  exact convert (by omega) q r

theorem release {y : Row} {w m : Nat} (e : 2≤w)
    (q : Sent y w (!b) (chain m s)) :
    Remain (frame y (ticks m)) (w+span m) (if b then m else 0) ∧
    drop (western (frame y (ticks m))) (w+span m)=s := by
  let n := 100+2*(ticks m)+192*m
  have v := view y n
  have l : (Field.register (!b)).length≤12 := by cases b <;> decide
  have f := (v.history e (u:=Field.register (!b)) (by unfold n;omega)).mpr q.1
  obtain ⟨u,r⟩ := issue (by omega) ⟨f⟩ ((v.tail (w:=w) (by omega)).trans q.2)
  rw [Nat.add_assoc] at u r
  refine ⟨((v.advance (ticks m)).history (by omega) ?_).mp u,?_⟩
  · rw [List.length_append,List.length_reverse,stack,train_size,show fence.length=26 by rfl]
    unfold n;split <;> omega
  rw [←(v.advance (ticks m)).tail (by unfold n;omega),r]

end Quad.Pulse.Beat.Toggle.Meet.Lane.Reset

end Rule30.Grid.Revisit.Visit
