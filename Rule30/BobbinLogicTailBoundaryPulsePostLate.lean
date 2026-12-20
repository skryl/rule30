import Rule30.BobbinLogicTailBoundaryPulsePostRuntime

/-! One stationary low crosses the fixed 25-cell detector after
1,488 ticks. The input may be disturbed on any beat. An unmodified
periodic clock never fires. This is a causal test, with no claim
that the command is supplied by a program. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Probe
variable {x : Row} {m k : Nat}

def place (x : Row) := HiddenTile.Fir.view x (-584)
def clockRow := place forever
def intervene (x : Row) := force x 5 false

theorem signal (h : primed x) :
    place x (-5)=true ∧ detector.fires (Rule30.run (intervene (place x)) 1488) := by
  have f := congrFun h.2 553
  rw [drop,western,←ordinary,one,if_pos rfl] at f
  have g : intervene (place x)=place (force x 589 false) := by
    funext z
    rw [intervene,force,place,place,HiddenTile.Fir.view,HiddenTile.Fir.view,force]
    simp only [show (z= -↑(5:Nat))=(-584+z= -↑(589:Nat)) by apply propext;omega]
  rw [g]
  exact ⟨f,report h⟩

theorem still (x : Row) (t : Nat)
    (h : frame x (t+12) (-1379-↑t)=frame x t (-1379-↑t)) :
    ¬detector.fires (Rule30.run (place x) t) := by
  apply forbidden
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,
    show -1379-↑t+↑(t+12:Nat)= -1379+(↑(12:Nat):Int) by omega] at h
  rw [place,HiddenTile.Fir.view_run,Ruler.frame,HiddenTile.Fir.view_run,
    HiddenTile.Fir.view,HiddenTile.Fir.view,←run_add]
  exact h

theorem silent (t : Nat) : ¬detector.fires (Rule30.run clockRow t) :=
  still _ _ (congrFun (clock t) _)

theorem anyBeat (k : Nat) :
    Rule30.run clockRow (start k) (-5)=true ∧
    detector.fires (Rule30.run (intervene (Rule30.run clockRow (start k))) 1488) := by
  rw [clockRow,place,HiddenTile.Fir.view_run]
  exact signal (ready k)

theorem positive (h : Echo.At x 36 (14*m)) (l : k<m) :
    Rule30.run (place x) (start k) (-5)=true ∧
    detector.fires (Rule30.run (intervene (Rule30.run (place x) (start k))) 1488) ∧
    (∀t,t≤start k+1488 → ¬detector.fires (Rule30.run (place x) t)) := by
  have a := signal (during h l)
  refine ⟨?_,?_,fun t r => still x t (drive h (by unfold start at *;omega) (by omega))⟩
  · rw [place,HiddenTile.Fir.view_run]
    exact a.1
  rw [place,HiddenTile.Fir.view_run]
  exact a.2

end Probe
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
