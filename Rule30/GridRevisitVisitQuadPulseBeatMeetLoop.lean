import Rule30.GridRevisitVisitQuadPulseBeatMeetMux

/-!
A composable physical instruction. Read the running indicator after k groups, AND it with b, then charge either lo or hi groups for the next instruction. All times and locations of instruction boundaries are independent of the actual answers.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Loop
open Three (western)
open Ruler (frame)
open Twin.Stage

structure Op where
  k : Nat
  b : Bool
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Op.test (o : Op) (h : Nat) := decide (o.k<h) && o.b
def Op.choose (o : Op) (z : Bool) := if z then o.hi else o.lo
def Op.act (o : Op) (h : Nat) := o.choose (o.test h)
def Op.slot (o : Op) (s : Tape) := delay o.k (plate o.b (Mux.arm o.lo o.hi s))
def Op.cost (o : Op) := 96*o.k+140+Mux.ticks o.lo o.hi
def Op.size (o : Op) := 223+Mux.span o.lo o.hi

structure Machine (x : Row) (w h : Nat) (s : Tape) : Prop where
  space : 2≤w
  live : Remain x w h
  payload : drop (western x) w=s

variable {x : Row} {w h j k : Nat} {o : Op} {s : Tape}

theorem watch (a : Remain x w (k+h)) (d : 2≤w) :
    drop (western (frame x (96*k))) w=fillTrace (stack (8*k)) (drop (western x) w) := by
  rw [Remain,expand] at a
  let n := 200*k+2
  have v := view x n
  have p := (v.history d (u:=(stack (8*k)).reverse)
    (by rw [List.length_reverse,stack,train_size];unfold n;omega)).mpr (Meet.take a)
  rw [Future,List.length_reverse,List.reverse_reverse,stack,train_size,
    show 12*(8*k)=96*k by omega] at p
  rw [←(v.advance (96*k)).tail (by unfold n;omega),Repeat.before,p,v.tail (by omega)]
  rfl

theorem Machine.behavior (m : Machine x w h (o.slot s)) (l : o.k≤h) :
    let y := frame x (96*o.k)
    western (frame y 40) (w+30)=o.test h ∧
    Sent (frame y 140) (w+223) (!o.test h) (Mux.arm o.lo o.hi s) ∧
    ∀z,Sent (frame (force (frame y 40) (w+30) z) 100) (w+223) (!z) (Mux.arm o.lo o.hi s) := by
  have u : Remain x w (o.k+(h-o.k)) := by rw [Nat.add_sub_of_le l];exact m.live
  have q := u.advance.input
  rw [show decide (0<h-o.k)=decide (o.k<h) by simp;omega] at q
  have d := watch u m.space
  rw [m.payload,Op.slot,delay,Repeat.packed] at d
  exact deliver m.space q d

theorem Machine.gate (m : Machine x w h (o.slot s)) (l : o.k≤h) :
    western (frame x (96*o.k+40)) (w+30)=o.test h := by
  rw [Ruler.add];exact (m.behavior l).1

theorem Machine.step (m : Machine x w h (o.slot s)) (l : o.k≤h) :
    Machine (frame x o.cost) (w+o.size) (o.act h) s := by
  obtain ⟨u,v⟩ := Mux.route (by omega) (m.behavior l).2.1
  rw [Op.cost,Ruler.add,Ruler.add,Op.size,←Nat.add_assoc]
  exact ⟨by omega,u,v⟩

theorem Machine.trial (m : Machine x w h (o.slot s)) (l : o.k≤h) (z : Bool) :
    let y := force (frame x (96*o.k+40)) (w+30) z
    Machine (frame y (100+Mux.ticks o.lo o.hi)) (w+o.size) (o.choose z) s := by
  obtain ⟨u,v⟩ := Mux.route (by omega) ((m.behavior l).2.2 z)
  dsimp only
  rw [Ruler.add _ (96*o.k),Ruler.add _ 100,Op.size,←Nat.add_assoc]
  exact ⟨by omega,u,v⟩

end Quad.Pulse.Beat.Toggle.Meet.Lane.Loop

end Rule30.Grid.Revisit.Visit
