import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoOrbit

/-! Stationary countdown readout. Three decrement plates cross 1896
rays in 1368 ticks. Waiting for 44 pulses on the unchanged stock takes
another 528 ticks. The next sample therefore occupies exactly the same
physical column. Nothing moves or modifies the prepared row from outside. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Post
variable {x : Row} {w i t m j : Nat}

theorem hold (a : At x w i) (l : t≤48*i) :
    drop (western (frame x t)) w=fillTrace (strip t) stock := by
  let n := 100+96*i
  have v := view x n
  have f := (v.history a.space (u:=(stack (4*i)).reverse)
    (by rw [List.length_reverse,stack,train_size];unfold n;omega)).mpr (Meet.take a.stored)
  rw [Future,List.length_reverse,List.reverse_reverse,stack,train_size,←stack,←multiple] at f
  rw [←(v.advance t).tail (by unfold n;omega),Repeat.before,Toggle.early f (by omega),
    v.tail (by omega),a.tape]

theorem wait (a : At x w (11+i)) : At (frame x 528) w i := by
  have g := a.stored
  rw [Reset.Stored,stack,Nat.mul_add,Nat.add_comm (4*11),append_train,
    List.reverse_append,List.append_assoc] at g
  have y := Meet.skip g
  rw [List.length_reverse,train_size] at y
  refine ⟨a.space,y,?_⟩
  rw [hold a (by omega),show 528=12*44 by rfl,multiple,stack,Field.cycle stable]

theorem three (a : At x w (i+3)) : At (frame x 1368) (w+1896) i := by
  have g := a.shift.shift.shift
  rw [←Ruler.add,←Ruler.add] at g
  exact g

theorem cycle (a : At x w (i+14)) : At (frame x 1896) (w+1896) i := by
  have e := three (i:=i+11) a
  rw [show i+11=11+i by omega] at e
  rw [show 1896=1368+528 by rfl,Ruler.add]
  exact wait e

def input (m : Nat) := Echo.input (7*m)
def start (j : Nat) := 1896*j
def beat (j : Nat) := start j+220
def site : Int := -92

theorem walk (z : At x 36 (14*m)) (l : j≤m) :
    At (frame x (start j)) (36+start j) (14*(m-j)) := by
  induction j with
  | zero =>
    rw [show start 0=0 by rfl,Ruler.origin,Nat.sub_zero]
    exact z
  | succ j ih =>
    have a := ih (by omega)
    rw [show 14*(m-j)=14*(m-(j+1))+14 by omega] at a
    rw [show start (j+1)=start j+1896 by unfold start;omega,Ruler.add,←Nat.add_assoc]
    exact cycle a

theorem boot (m : Nat) : At (input m) 36 (14*m) := by
  rw [show 14*m=2*(7*m) by omega]
  exact Echo.start _

theorem visited (l : j≤m) :
    At (frame (input m) (start j)) (36+start j) (14*(m-j)) := walk (boot m) l

theorem signal (l : j≤m) :
    Rule30.run (input m) (beat j) site=decide (j<m) := by
  have g := Echo.report (visited l).stage
  rw [←Ruler.add,←Ruler.add,Ruler.frame,
    show 2-↑(36+start j+278:Nat)+↑(start j+(216+4):Nat)=site by unfold site;omega,
    show decide (0<14*(m-j))=decide (j<m) by simp;omega] at g
  exact g

theorem first (m : Nat) :
    (∀j,j<m → Rule30.run (input m) (beat j) site=true) ∧
    Rule30.run (input m) (beat m) site=false := by
  refine ⟨fun j l => ?_,?_⟩
  · rw [signal (by omega),decide_eq_true l]
  rw [signal (by omega),decide_eq_false (by omega)]

end Post
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo
