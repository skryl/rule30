import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoGate

/-!
Unbounded countdown on two common literal exteriors of periods 632 and 20. The first low gate is produced at the first underflow on the one installed orbit. This gate moves west by 176 sites per step.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo
open Three (western)
open Ruler (frame)
open Twin.Stage

def input (h : Nat) := Loop.install h stock
def cut (j : Nat) := 36+632*j
def date (j : Nat) := 456*j
def reportTime (j : Nat) := date j+220
def site (j : Nat) := -(92: Int)-176*↑j

structure At (x : Row) (w i : Nat) : Prop where
  space : 2≤w
  stored : Reset.Stored x w (4*i)
  tape : drop (western x) w=stock

variable {x : Row} {w h i j : Nat}

theorem west (h i : Nat) : input h (-↑(36+i:Nat))=stock i :=
  congrFun (Loop.ready h stock).payload i

theorem east (h : Nat) (p : Int) (l : ↑(Loop.shift h)<p) : input h p=Three.wind 4 p :=
  Loop.east _ _ _ l

theorem start (h : Nat) : At (input h) 36 (2*h) := by
  have g := Loop.ready h stock
  refine ⟨g.space,?_,g.payload⟩
  rw [show 4*(2*h)=8*h by omega]
  exact g.live

theorem At.stage (q : At x w i) : Output (frame x 216) (w+278) i afterTest :=
  emit q.space q.stored (q.tape.trans panel)

theorem At.shift (q : At x w (i+1)) : At (frame x 456) (w+632) i := by
  have t := renew (by omega) q.stage
  rw [show 456=216+240 by rfl,show w+632=w+278+354 by omega,Ruler.add]
  exact ⟨by omega,t.1,t.2⟩

theorem orbit (l : j≤2*h) : At (frame (input h) (date j)) (cut j) (2*h-j) := by
  induction j with
  | zero => rw [date,Ruler.origin];exact start _
  | succ j ih =>
    have t := ih (by omega)
    rw [show 2*h-j=2*h-(j+1)+1 by omega] at t
    rw [show date (j+1)=date j+456 by unfold date;omega,Ruler.add,
      show cut (j+1)=cut j+632 by unfold cut;omega]
    exact t.shift

theorem output (l : j≤2*h) :
    Output (frame (input h) (date j+216)) (cut j+278) (2*h-j) afterTest := by
  rw [Ruler.add]
  exact (orbit l).stage

theorem signal (l : j≤2*h) :
    Rule30.run (input h) (reportTime j) (site j)=decide (j<2*h) := by
  have g := report (output l)
  rw [←Ruler.add,show date j+216+4=reportTime j by unfold reportTime;omega,Ruler.frame,
    show (2-↑(cut j+278:Nat)+↑(reportTime j):Int)=site j by unfold site reportTime cut date;omega,
    show decide (0<2*h-j)=decide (j<2*h) by simp;omega] at g
  exact g

theorem firstLow (h : Nat) :
    (∀j,j<2*h → Rule30.run (input h) (reportTime j) (site j)=true) ∧
    Rule30.run (input h) (reportTime (2*h)) (site (2*h))=false := by
  refine ⟨fun j l => ?_,?_⟩
  · rw [signal (by omega),decide_eq_true l]
  rw [signal (by omega),decide_eq_false (by omega)]

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo

end Rule30.Grid.Revisit.Visit
