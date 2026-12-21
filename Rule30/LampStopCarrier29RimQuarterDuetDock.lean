import Rule30.LampStopBorrowDockWest
import Rule30.LampStopCarrier29RimQuarterDuetWire

/-! Send the high digit of the working pair to a stationary all-time detector. The same orbit continues to carry the entire unspent delay. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet

namespace Sensor
open Output (Script)
open Grid.Revisit.PhaseCounter
open Borrow
open HiddenTile.Register (detector)

def position (N T : Nat) := (↑T:Int)-↑(N+10:Nat)-Dock.port T
def endTape (T : Nat) : RingScan.Tape := fun i => Dock.terminal T (Dock.port T-↑i-1)
def translate (x : Row) (j : Int) : Row := fun i => x (i+j)

theorem move (x : Row) (j i : Int) (t : Nat) :
    run (translate x j) t i=run x t (i+j) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
      show i-1+j=i+j-1 by omega,show i+1+j=i+j+1 by omega]

theorem dock {x : Row} {N T : Nat} {b : Bool}
    (g : Rearm.West (frame x T) (N+11)=endTape T)
    (p : frame x T (-↑(N+10:Nat))=(!b)) :
    Landing.Boundary (translate x (position N T)) T T b := by
  constructor
  · intro i l
    have a : frame x T (-↑(N+11+(Dock.port T-i-1).toNat:Nat))=
        endTape T (Dock.port T-i-1).toNat := congrFun g _
    rw [Ruler.frame,endTape,show Dock.port T-↑(Dock.port T-i-1).toNat-1=i by omega] at a
    rw [move,position]
    exact (congrArg (run x T) (by omega)).trans a
  rw [move,position]
  exact (congrArg (run x T) (show _= -↑(N+10:Nat)+↑T by omega)).trans p

def dateAt (v : List Bool) (u : Script) (d : Bool) (r : Nat) :=
  Output.time v u+(date d r+8)

def native (v : List Bool) (u : Script) (q d : Bool) (r : Nat) :=
  load v u d (install q d r (endTape (dateAt v u d r)))

def placed (v : List Bool) (u : Script) (q d : Bool) (r : Nat) :=
  translate (native v u q d r) (position (index v u) (dateAt v u d r))

variable (v : List Bool) (u : Script) (q d : Bool) (r : Nat)

theorem delivery :
    let x := frame (native v u q d r) (Output.time v u)
    Report x (index v u) d (Output.value v u) ∧
    Rearm.West x (index v u)=install q d r (endTape (dateAt v u d r)) := by
  have h : Rearm.Machine (frame (native v u q d r) (Output.time v u))
      (Output.cut v u) (Output.value v u) (mount d (install q d r (endTape (dateAt v u d r)))) := by
    rw [Output.time,Ruler.add]
    exact u.run (Rearm.arm_read _ _)
  exact (attached h).2

theorem landing (l : 4*r≤lag d (Output.value v u))
    (a : Accept q (running d (Output.value v u) r)) :
    Landing.Boundary (placed v u q d r) (dateAt v u d r) (dateAt v u d r)
      (active q d (Output.value v u) r) := by
  obtain ⟨h,w⟩ := delivery v u q d r
  obtain ⟨z,i⟩ := relay h (by unfold index Register.Echo.port;omega) w l a
  apply dock
  · rw [dateAt,Ruler.add];exact z
  rw [dateAt,Ruler.add];exact i

theorem alarm (l : 4*r≤lag d (Output.value v u))
    (a : Accept q (running d (Output.value v u) r)) (t : Nat) :
    detector.fires (run (placed v u q d r) t) ↔
      t=Dock.date (dateAt v u d r) ∧ active q d (Output.value v u) r=true :=
  (landing v u q d r l a).detect (k:=0) rfl t

theorem beyond (i : Int) (h : 19≤i+position (index v u) (dateAt v u d r)) :
    placed v u q d r i=
      Carrier29.east 0 (i+position (index v u) (dateAt v u d r)+1).toNat := by
  rw [placed,translate,native,load,Rearm.arm,if_neg (by omega),
    Carrier29.board,if_pos (by omega),Carrier29.tip,if_neg (by omega)]

theorem still (j : Nat) (l : lag d (Output.value v u)=4*j) :
    Cue (frame (native v u q d r) (age v u d)) (index v u) j
      (odd (Output.value v u)) (lowBit d (Output.value v u)) (seed q r) := by
  obtain ⟨h,w⟩ := delivery v u q d r
  rw [age,Ruler.add]
  exact cue h (prepared h (by unfold index Register.Echo.port;omega) w).1 l

theorem same (t : Nat) (i : Int) :
    run (placed v u q d r) t (i+↑t-position (index v u) (dateAt v u d r))=
      frame (native v u q d r) t i := by
  rw [placed,move,Int.sub_add_cancel,Ruler.frame]

end Sensor

end Adjust.Quarter.Duet
end Rule30.LampStop.Carrier29.Rim
