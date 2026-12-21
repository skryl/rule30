import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanBeacon
import Rule30.LampStopCarrier29RimQuarterDuetBridgeWall

/-! Finite patches with two fixed tails in absolute phase.
The input sits east of all the new cells. Its active bit differs
from the silent version at one initial location. The period at the
west is 3741 and the period at the east is 35. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile

namespace Board

def west (v : Cells) (j : Nat) := (dawn (v (j/3741))).testBit (j%3741)
def seed (v : Cells) (x : List Bool) (live : Bool) : Row := fun i =>
  if i≤ -2 then west v (-i-2).toNat
  else Carrier29.board live x (i-↑(715*x.length:Nat))

def pin (x : List Bool) : Int := 8+↑(715*x.length:Nat)

def ordinary : Cells := fun _ => true
def slots (w : List Bool) := List.replicate (25*w.length) true ++ copies 37 w ++
  List.replicate (141*w.length) false

def count (w : List Bool) := 93*w.length+w.count true
def board (w : List Bool) (live : Bool) := seed ordinary (slots w) live

variable {v : Cells} {x : List Bool} {m : Nat}

theorem stocked (v : Cells) (x : List Bool) (b : Bool) : Fresh (seed v x b) 2 v := by
  intro k i l
  change seed v x b (-↑(2+3741*k+i:Nat))=_
  rw [seed,if_pos (by omega),west,show (-(-↑(2+3741*k+i:Nat))-2:Int).toNat=3741*k+i by omega,
    show (3741*k+i)/3741=k by omega,show (3741*k+i)%3741=i by omega]

theorem control (v : Cells) (x : List Bool) (i : Int) :
    seed v x true i=(if i=pin x then false else seed v x false i) ∧
    seed v x false (pin x)=true := by
  have f := Carrier29.control x (i-↑(715*x.length:Nat))
  constructor
  · by_cases e : i≤ -2
    · rw [if_neg (by unfold pin;omega),seed,seed,if_pos e,if_pos e]
    simp only [seed,if_neg e,f.1,
      show i-↑(715*x.length:Nat)=8 ↔ i=pin x by unfold pin;omega]
  rw [seed,if_neg (by unfold pin;omega),pin,Int.add_sub_cancel]
  exact f.2

theorem quiet (v : Cells) (l : x.length=203*m) :
    Quiet (seed v x false) 2 23 := by
  intro t
  let y := Sensor.translate (Carrier29.board false x) (-↑(715*x.length:Nat))
  have e : ∀i≥(-1:Int),seed v x false i=y i := by
    intro i h
    unfold y
    rw [seed,if_neg (by omega),Sensor.translate,Int.sub_eq_add_neg]
  have g := Carrier29.silent x []
  rw [List.append_nil,Carrier29.port] at g
  have u : trit (seed v x false) 2 t=trit y 2 t := by
    rw [Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
      Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]
  rw [u,Wall.translate,g t]
  exact clock_congr (by unfold Carrier29.offset;omega)

theorem active (v : Cells) (l : x.length=203*m) :
    Arrival (seed v x true) 2 23 (6+29*(3416*m+x.count true)) := by
  have w := (Carrier29.visit x []).1
  rw [List.append_nil,Carrier29.port,Carrier29.date,Carrier29.cost,
    show 6+(488*x.length+29*x.count true)=6+29*(3416*m+x.count true) by omega] at w
  have h := Wall.initial w
  have d : Arrival (seed v x true) 2 (Carrier29.offset x)
      (6+29*(3416*m+x.count true)) := by
    apply Meter.same h
    intro i r
    rw [seed,if_neg (by omega),Sensor.translate,Int.sub_eq_add_neg]
  refine ⟨by omega,?_,d.active⟩
  intro i r
  exact (d.prior i r).trans (clock_congr (by unfold Carrier29.offset;omega))

theorem right (v : Cells) (b : Bool) (l : x.length=203*m) (i : Int)
    (e : 19+↑(715*x.length:Nat)≤i) : seed v x b i=Wall.eastern 0 i := by
  rw [seed,if_neg (by omega),Carrier29.board,if_pos (by omega),Carrier29.tip,if_neg (by omega),
    Wall.eastern,Carrier29.east,Carrier29.east]
  rw [show (i-↑(715*x.length:Nat)+1).toNat%35=((i-↑(715*0:Nat)+1)%35).toNat%35 by omega]

theorem left (b : Bool) (l : ∀j≥m,v j=true) (i : Int) (e : i≤ -2-↑(3741*m:Nat)) :
    seed v x b i=west ordinary (-i-2).toNat := by
  rw [seed,if_pos (by omega),west,l _ (by omega)]
  rfl

theorem leftCycle (r : Nat) : west ordinary (r+3741)=west ordinary r := by
  rw [west,west,show (r+3741)%3741=r%3741 by omega]
  rfl

theorem length (w : List Bool) : (slots w).length=203*w.length := by
  simp only [slots,List.length_append,Rim.width,List.length_replicate]
  omega

theorem charge (w : List Bool) :
    3416*w.length+(slots w).count true=37*count w := by
  simp [slots,List.count_append,List.count_replicate,Rim.tally,count]
  omega

theorem reach (j : Nat) : address ordinary j=37*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [address,ih,Nat.mul_succ]
    rfl

theorem ready (w : List Bool) :
    Arrival (board w true) 2 23 (6+29*address ordinary (count w)) := by
  rw [reach,←charge]
  exact active _ (length w)

theorem receiver (w : List Bool) (b : Bool) :
    (∃t,fires (run (board w b) t)) ↔ b=true := by
  cases b
  · refine ⟨?_,fun h => by contradiction⟩
    rintro ⟨t,h⟩
    exact ((stocked _ _ _).noAlarm (quiet ordinary (length w)) t h).elim
  refine ⟨fun _ => rfl,fun _ => ⟨date (count w),?_⟩⟩
  exact ((stocked _ _ _).select (ready w)).2.mpr rfl

theorem prior (w : List Bool) (j : Nat) (l : j<count w) :
    run (board w true) (date j) (-469)=false ∧ ¬fires (run (board w true) (date j)) :=
  (stocked _ _ _).low (ready w) l

end Board

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile
end Rule30.LampStop.Carrier29.Rim
