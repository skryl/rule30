import Rule30.LampStopCarrier29RimSplit
import Rule30.LampStopCarrier29RimAlarm
import Rule30.LampStopCarrier29MeterBoard

/-! Input slots, five constant slots, a divider, then an endless receiver.
Only the input length sets the divider phase. -/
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
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def base (w : List Bool) := 6+488*(padded w).length
def gate (w : List Bool) := port (padded w)
def align (w : List Bool) := (58-base w%58)%58
def mouth (w : List Bool) := gate w+1835
def phase (w : List Bool) := align w+4
def arrival (w : List Bool) := first (base w) (w.count true)+1446

def field (p r : Nat) := (Plate.cell.word (p+9*(r/293))).testBit (r%293)

def install (fire : Bool) (w : List Bool) : Row := fun j =>
  if j≤ -↑(mouth w) then field (phase w) (-j-↑(mouth w)).toNat
  else if j≤ -↑(gate w) then (Plate.divider.word (align w)).testBit (-j-↑(gate w)).toNat
  else board fire (padded w) j

theorem earlier (fire : Bool) (w : List Bool) (j : Int) (l : 1-↑(gate w)≤j) :
    install fire w j=board fire (padded w) j := by
  rw [install,if_neg (by unfold mouth;omega),if_neg (by omega)]

theorem cells (fire : Bool) (w : List Bool) :
    Stock (install fire w) (mouth w) (phase w) := by
  intro k i l
  change i<293 at l
  rw [install,if_pos (by omega),field]
  have m : ((- -↑(mouth w+293*k+i:Nat):Int)-↑(mouth w)).toNat=293*k+i := by omega
  rw [m,show (293*k+i)/293=k by omega,show (293*k+i)%293=i by omega]

theorem divider (fire : Bool) (w : List Bool) :
    Slot (install fire w) (gate w) (align w) .divider := by
  intro i l
  change i<1835 at l
  rw [install,if_neg (by unfold mouth;omega),if_pos (by omega),
    show ((- -↑(gate w+i:Nat):Int)-↑(gate w)).toNat=i by omega]

theorem occurrence (w : List Bool) : date (padded w)=base w+29*w.count true := by
  unfold date cost base
  rw [exactCount]
  omega

theorem pressed (w : List Bool) :
    Edge (install true w) (mouth w) (phase w) (arrival w) (burst (odd (w.count true))) := by
  have a := (visit (padded w) []).1
  rw [List.append_nil,occurrence] at a
  apply divide (by unfold port;omega) (Meter.same a (earlier true w))
    (by unfold align;omega) _ (divider true w)
  rw [←occurrence]
  intro i l
  have h := boosted w i l
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add] at h ⊢
  rw [Ruler.same (earlier true w) _ _ (by unfold gate;omega),Ruler.same (earlier true w) _ _ (by unfold gate;omega)]
  exact h

theorem recurring (w : List Bool) :
    Wave (install true w) (mouth w) (phase w) (arrival w) (odd (w.count true)) :=
  follow (pressed w) (by unfold mouth;omega) (cells true w)

theorem locked (w : List Bool) (t : Nat) :
    trit (install false w) (mouth w) t=mode (phase w+t) := by
  have a := silent (padded w) []
  rw [List.append_nil] at a
  have g : Quiet (install false w) (gate w) (offset (padded w)) := by
    intro i
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.same (earlier false w) _ _ (by omega),
      Ruler.same (earlier false w) _ _ (by omega)]
    exact a i
  exact stillDivider g (divider false w) (by unfold align offset base;omega) t

theorem control (w : List Bool) (j : Int) :
    install true w j=(if j=8 then false else install false w j) ∧ install false w 8=true := by
  obtain ⟨h,e⟩ := Carrier29.control (padded w) j
  refine ⟨?_,by rw [earlier _ _ _ (by omega),e]⟩
  by_cases l : 1-↑(gate w)≤j
  · rw [earlier _ _ _ l,earlier _ _ _ l,h]
  rw [install,install,if_neg (by omega : j≠8),if_pos (by omega : j≤ -↑(gate w)),
    if_pos (by omega : j≤ -↑(gate w))]

end Rule30.LampStop.Carrier29.Rim
