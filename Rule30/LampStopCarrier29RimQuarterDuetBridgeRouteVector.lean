import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteBus
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteBlock
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteFirst

/-! A finite word for each possible selected address. The first reply
supplies the start of a common physical clock for every subsequent
operand. Probe coordinates after that event are independent of the
selector, the address, the capacity and all the loaded values. -/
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
set_option exponentiation.threshold 8192


namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Bus

def slots (d : Nat) (w : List Bool) :=
  List.replicate (34*((d+1)*w.length)) true ++ copies (150*(d+1)) w ++
    List.replicate (19*((d+1)*w.length)) false
def pack (z : Bank) (m : Nat) : Bank := List.replicate (46*m) ((false,[]) : Command) ++ z
def uses (d : Nat) := 75*(d+1)
def arm (w : List Bool) (a b : Bool) := 2*w.count true+(Logic.output a b).toNat
def offset (w : List Bool) (a b : Bool) := 46*w.length+arm w a b
def time (d : Nat) (w : List Bool) (a b : Bool) :=
  boot (uses d)+Tile.date (span d * offset w a b)
def start (d : Nat) (z : Bank) (w : List Bool) (a b fire : Bool) :=
  station (board a b (uses d) (cells d (pack z w.length)) (slots d w) fire) (uses d)

variable {z : Bank} {w : List Bool} {a b : Bool} {d i t : Nat}

theorem length (d : Nat) (w : List Bool) : (slots d w).length=203*((d+1)*w.length) := by
  simp only [slots,List.length_append,Rim.width,List.length_replicate,Nat.mul_assoc]
  omega

theorem weight (d : Nat) (w : List Bool) :
    3416*((d+1)*w.length)+(slots d w).count true=uses d*(46*w.length+2*w.count true) := by
  rw [Nat.mul_add (uses d)]
  simp [slots,List.count_append,List.count_replicate,Rim.tally,uses,Nat.mul_assoc]
  rw [Nat.mul_left_comm (d+1) 46,Nat.mul_left_comm (d+1) 2]
  omega

theorem bounded (h : 2*w.length+2≤z.length) : arm w a b<z.length := by
  have l : w.count true≤w.length := List.count_le_length
  unfold arm
  cases Logic.output a b <;> simp <;> omega

theorem room (h : arm w a b<z.length) : offset w a b<(pack z w.length).length := by
  simp only [offset,pack,List.length_append,List.length_replicate]
  omega

theorem chosen (h : arm w a b<z.length) :
    (pack z w.length)[offset w a b]'(room h)=z[arm w a b] := by
  simp [pack,offset,List.getElem_append_right,Nat.add_sub_cancel_left]

theorem answer (d : Nat) (h : arm w a b<z.length) :
    Selected (start d z w a b true) (time d w a b) z[arm w a b].1
      (Tile.suffix (cells d (pack z w.length)) (span d * offset w a b)) := by
  have q := header d (room h)
  rw [chosen h] at q
  rw [←q]
  apply receive a b _ _ (length d w) (by unfold uses;omega)
  rw [weight,price d (Nat.le_of_lt (room h)),←Nat.mul_add,uses,offset,arm,Nat.add_assoc]

theorem first (d : Nat) (h : arm w a b<z.length) (fire bit : Bool) (t : Nat) :
    Tile.Response (start d z w a b fire) t bit ↔
      fire=true ∧ t=time d w a b ∧ bit=z[arm w a b].1 := by
  cases fire
  · exact ⟨fun g => (silent a b (uses d) _ (length d w) (by unfold uses;omega) t g.here).elim,
      fun y => by cases y.1⟩
  refine ⟨fun g => ⟨rfl,g.unique (answer d h).first⟩,?_⟩
  rintro ⟨_,rfl,rfl⟩
  exact (answer d h).first

def delay (i : Nat) (op : Fan.Op) := 2596+5307*i+Fan.age op
def atSite (i : Nat) (op : Fan.Op) : Int :=
  -1552-↑(2175*i:Nat)+↑(Fan.age op)-↑(Fan.pos op)

theorem clock (i : Nat) (op : Fan.Op) :
    tick (183*i) op=delay i op ∧ site (2*i) (183*i) op=atSite i op := by
  unfold site tick delay atSite
  omega

/-- Simultaneous truth tables on the unmodified physical trajectory. -/
theorem vector (h : arm w a b<z.length) (l : i<d) (f : Bool → Bool → Bool) :
    let c := z[arm w a b]
    run (start d z w a b true) (time d w a b+delay i (code f)) (atSite i (code f))=
      f c.1 (data c i) := by
  have g := stream (answer d h) (2*i) f
  rw [pairs (room h) (Nat.le_of_lt l),(operand (room h) l).1,chosen h,
      (clock i (code f)).1,(clock i (code f)).2] at g
  exact g

/-- The diagnostic flips just the first reply. No later cell is edited. -/
theorem edited (h : arm w a b<z.length) (l : i<d) (e : Bool) (f : Bool → Bool → Bool) :
    let c := z[arm w a b]
    let y := Tile.change (run (start d z w a b true) (time d w a b)) e
    run y (delay i (code f)) (atSite i (code f))=f (c.1 ^^ e) (data c i) := by
  have g := diagnostic (answer d h) e (2*i) f
  rw [pairs (room h) (Nat.le_of_lt l),(operand (room h) l).1,chosen h,
      (clock i (code f)).1,(clock i (code f)).2] at g
  exact g

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Bus
end Rule30.LampStop.Carrier29.Rim
