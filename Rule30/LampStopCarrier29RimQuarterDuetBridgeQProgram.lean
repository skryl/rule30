import Rule30.LampStopCarrier29RimQuarterDuetBridgeQSelect
import Rule30.LampStopCarrier29RimQuarterDuetBridgeAlign

/-! A fixed setup for words of bounded length. The second
counter and the stationary detector are installed for test j. The four
rays of the first NAND keep operating until the actual departure, which
is j plus the hamming weight and is not supplied to the installer. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Scheduled
open Rearm (Machine)
open Grid.Revisit.PhaseCounter
open Borrow
open HiddenTile.Register (detector)

def width (k : Nat) := 35*k
def fits (k j : Nat) (w : List Bool) := j+w.length≤width k
def slots (k j : Nat) (w : List Bool) :=
  List.replicate j true++w++List.replicate (width k-(j+w.length)) false
def port (ds : List Bool) (q : Bank) := 6+Binary.Nand.widthAt ds q
def contact (k i : Nat) := Wall.boot (width k)+29*i
def after (k j : Nat) (ds : List Bool) (q : Bank) :=
  contact k j+2+Binary.Nand.date ds q
def final (k j : Nat) (ds : List Bool) (q : Bank) := after k j ds q+moment false 0
def stock (k j : Nat) (b : Bool) (ds : List Bool) (q : Bank) :=
  Q.install b j (Binary.Nand.setup ds q (Chain.closer false (final k j ds q)))
def raw (k j : Nat) (b : Bool) (ds : List Bool) (q : Bank) (w : List Bool) :=
  Wall.startFrom (width k) (stock k j b ds q) (slots k j w)
def offset (k j : Nat) (ds : List Bool) (q : Bank) :=
  Sensor.position (port ds q+9717) (final k j ds q)
def board (k j : Nat) (b : Bool) (ds : List Bool) (q : Bank) (w : List Bool) :=
  Sensor.translate (raw k j b ds q w) (offset k j ds q)
def alarmDate (k j : Nat) (ds : List Bool) (q : Bank) := Dock.date (final k j ds q)
def assigned (w : List Bool) (b : Bool) (ds : List Bool) (q : Bank) :=
  Binary.Nand.tally ds q (Binary.Double.one (decide (w.count true=0)) b)

variable {k j : Nat} {w : List Bool}

theorem length (h : fits k j w) : (slots k j w).length=width k+203*0 := by
  simp only [slots,List.length_append,List.length_replicate]
  unfold fits at h
  omega

theorem weight (k j : Nat) (w : List Bool) :
    3416*0+(slots k j w).count true=j+w.count true := by
  simp [slots,List.count_append,List.count_replicate]

variable (b : Bool) (ds : List Bool) (q : Bank)

theorem launched (h : fits k j w) :
    Machine (frame (raw k j b ds q w) (Wall.boot (width k))) 2
      (j+w.count true) (stock k j b ds q) := by
  have g := Wall.launchFrom (stock k j b ds q) _ (length h)
  rw [weight] at g
  exact g

theorem ongoing (h : fits k j w) (i : Nat) (l : i≤j+w.count true) :
    let x := board k j b ds q w
    let t := contact k i
    let f := decide (i=j+w.count true)
    run x t (↑t-1-offset k j ds q)=f ∧
    run x (t+2) (↑t-3-offset k j ds q)=Binary.Double.one f b := by
  have e := Q.returns (b:=b) (j:=j) (s:=Binary.Nand.setup ds q
    (Chain.closer false (final k j ds q))) (launched b ds q h) i l
  rw [Rapid.bit,Rapid.bit,←Ruler.add,←Ruler.add,←Nat.add_assoc (Wall.boot _),Ruler.frame,Ruler.frame] at e
  dsimp only
  rw [board,Sensor.move,Sensor.move,contact,
    show ↑(Wall.boot (width k)+29*i:Nat)-1-offset k j ds q+offset k j ds q=
      (1:Int)-↑(2:Nat)+↑(Wall.boot (width k)+29*i:Nat) by omega,
    show ↑(Wall.boot (width k)+29*i:Nat)-3-offset k j ds q+offset k j ds q=
      (1:Int)-↑(2+4:Nat)+↑(Wall.boot (width k)+29*i+2:Nat) by omega]
  exact e

theorem execute (h : fits k j w) :
    Machine (frame (raw k j b ds q w) (after k j ds q)) (port ds q)
      (Bridge.code false (assigned w b ds q)) (Chain.closer false (final k j ds q)) := by
  have e := Q.run (j:=j) (b:=b) (ds:=ds) (q:=q) (s:=Chain.closer false (final k j ds q))
    (launched b ds q h) (Nat.le_add_right _ _)
  rw [←Ruler.add,show decide (j=j+w.count true)=decide (w.count true=0) by
    rw [decide_eq_decide];omega] at e
  rw [after,contact,Nat.add_assoc (Wall.boot _),Nat.add_assoc (Wall.boot _)]
  exact e

theorem reached (h : fits k j w) :
    Landing.Boundary (board k j b ds q w) (final k j ds q) (final k j ds q)
      (!decide (0<assigned w b ds q)) := Chain.reached (execute b ds q h)

theorem alarm (h : fits k j w) (t : Nat) :
    detector.fires (run (board k j b ds q w) t) ↔
      t=alarmDate k j ds q ∧ assigned w b ds q=0 := by
  rw [(reached b ds q h).detect (k:=0) rfl,alarmDate]
  simp

theorem common (k j : Nat) (w v : List Bool) (i : Int) (l : i+offset k j ds q≤ -2) :
    board k j b ds q w i=board k j b ds q v i := by
  rw [board,board,Sensor.translate,Sensor.translate,raw,raw,Wall.startFrom,Wall.startFrom,
    if_pos l,if_pos l]

end Adjust.Quarter.Duet.Bridge.Rings.Scheduled
end Rule30.LampStop.Carrier29.Rim
