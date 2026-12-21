import Rule30.LampStopCarrier29RimQuarterDuetZero

/-! The physical decision bit is also the next high operand. Inverting only that cell inverts the all-time alarm and every later high read. -/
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

def flipped (x : Row) (T : Nat) : Row := fun i =>
  if i=Dock.port T then !(run x T i) else run x T i

def exhibit (x : Row) (T t : Nat) :=
  if t<T then run x t else run (flipped x T) (t-T)

variable {x : Row} {b : Bool} {T : Nat}

theorem toggled (h : Landing.Boundary x T T b) :
    Landing.Boundary (flipped x T) T 0 (!b) := by
  constructor
  · intro i l
    rw [run,flipped,if_neg (by omega),h.west _ l]
  rw [run,flipped,if_pos rfl,h.control]

theorem later (x : Row) (T t : Nat) (l : T≤t) :
    Rightmost (exhibit x T t) (run x t) (Dock.port T+↑(t-T:Nat)) := by
  have e : Rightmost (flipped x T) (run x T) (Dock.port T) := by
    constructor
    · simp [flipped]
    intro i g
    rw [flipped,if_neg (by omega)]
  have z := e.after (t-T)
  rw [←run_add,Nat.add_sub_of_le l] at z
  rwa [exhibit,if_neg (by omega)]

theorem reversed (h : Landing.Boundary x T T b) (t : Nat) :
    detector.fires (exhibit x T t) ↔ t=Dock.date T ∧ b=false := by
  rw [exhibit]
  split
  · rw [h.detect (k:=0) rfl]
    have l : T≤Dock.date T := by unfold Dock.date HiddenTile.Turn.report;omega
    omega
  rw [(toggled h).detect (k:=T) (by omega),Nat.sub_add_cancel (by omega)]
  simp

theorem experiment (v : List Bool) (u : Script) (t : Nat) :
    let y := placed v u false true 0
    let m := dateAt v u true 0
    (detector.fires (run y t) ↔ t=Dock.date m ∧ Output.value v u=0) ∧
    (detector.fires (exhibit y m t) ↔ t=Dock.date m ∧ Output.value v u≠0) ∧
    (m≤t → Rightmost (exhibit y m t) (run y t)
      (↑t-↑(index v u+10:Nat)-position (index v u) m)) := by
  refine ⟨exactZero _ _ _,?_,?_⟩
  · rw [reversed (landing v u false true 0 (by omega) (by intro h;contradiction))]
    by_cases p : (Output.value v u+1)/2%2=1 <;> simp [active,answer,running,lag,halfUp,odd,p] <;> omega
  intro l
  have e := later (placed v u false true 0) _ _ l
  rw [show (↑t:Int)-↑(index v u+10:Nat)-position (index v u) (dateAt v u true 0)=
      Dock.port (dateAt v u true 0)+↑(t-dateAt v u true 0:Nat) by unfold position;omega]
  exact e

end Sensor

end Adjust.Quarter.Duet
end Rule30.LampStop.Carrier29.Rim
