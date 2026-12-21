import Rule30.LampStopCarrier29RimQuarterDuetBridgeWake
import Rule30.LampStopCarrier29RimQuarterDuetBridgePeriod

/-! The receiver used to launch another bank is also an arithmetic
register that remains in use by the older countdown. -/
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

namespace Adjust.Quarter.Duet.Bridge
open Rearm (West Machine)

structure Seat (x : Row) (n r : Nat) (b : Bool) (s : RingScan.Tape) : Prop where
  working : Tap.Working x n r b
  west : West (frame x 8) (n+11)=receiver s

variable {x : Row} {n r : Nat} {b d : Bool} {s : RingScan.Tape} {a : Bank}

theorem mounted (h : Machine x n (code d r) (place d a s)) :
    Seat (frame x (base d)) (n+9717) r (!d) (Return.body (expand a) s) := by
  obtain ⟨_,u,w⟩ := attached
    (s:=Sensor.install false d 0 (receiver (Return.body (expand a) s))) h
  have e := (Sensor.relay u (by omega) w (by omega) (by intro h;contradiction)).1
  rw [date,Nat.mul_zero,Nat.add_zero,Ruler.add] at e
  exact ⟨countdown h,e⟩

theorem Seat.initial (h : Seat x n r b s) :
    Tap.cells x n=((true,true),(false,false)) := by
  have f (j : Nat) (l : j<4) :
      frame x 8 (-↑(n+11+j:Nat))=plate.testBit j := by
    change West (frame x 8) (n+11) j=_
    rw [h.west,receiver,Rearm.prep,Rec.concat,if_pos (by omega)]
  unfold Tap.cells Tap.block Tap.atRay
  rw [f 0 (by decide),f 1 (by decide),f 2 (by decide),
    show n+11+2+1=n+11+3 by omega,f 3 (by decide)]
  decide

theorem Seat.valid (h : Seat x n r b s) (i : Nat) (l : Tap.trial i≤r) :
    let t := Tap.dateAt i
    let live := decide (Tap.trial i<r)
    frame x t (-↑(n+10:Nat))=live ∧
    Tap.rest (frame x (t+1)) n=Tap.pulse live 0 ∧
    Tap.rest (frame x (t+1)) (n+2)=Tap.input i ∧
    Tap.rest (frame x (t+2)) (n+2)=Tap.pulse live (Tap.input i) :=
  Tap.physical h.working h.initial l

theorem Seat.causal (h : Seat x n r b s) (i : Nat) (l : Tap.trial i≤r) :
    let t := Tap.dateAt i
    let y := change (frame x t) n true
    Tap.rest (frame y 1) n≠Tap.rest (frame x (t+1)) n ∧
    Tap.rest (frame y 2) (n+2)≠Tap.rest (frame x (t+2)) (n+2) :=
  Tap.different h.working h.initial l

end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
