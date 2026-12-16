import Rule30.PentaTollStationMode
import Rule30.PentaTollAction

/-! The mode determines the emission and the local map
determines the next packet. The only external operation
permitted by this interface is raising an initially low pin. -/
namespace Rule30.Penta.Toll.Station
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Five (Device Held)
open Chart (Pair Label)
set_option Elab.async false

def raise (x : Row) (u : Bool) : Row := fun j => if j= -1 then x j || u else x j

theorem off (x : Row) : raise x false=x := by
  funext j
  simp [raise]

structure Card where
  mode : Mode
  dest : Label
  bit : Bool

namespace Card

def map (c : Card) := fun s => c.dest (Chart.decode c.mode.image s)
def endTape (c : Card) (y : Row) :=
  Splice.Signal.loadMap c.map (Gate.tail (skew (skew (skew y))))
def load (c : Card) (b : Bool) (y : Row) := Dense.load (c.mode.list b) (c.endTape y)

def slot (c : Card) : Slot where
  load := c.load c.bit
  guard := by
    intro x y n h
    have t := Dense.pins Gate.pad.safe (skewPins (skewPins (skewPins h)))
    rw [Gate.padCost] at t
    have e := Dense.pins (c.mode.guarded c.bit) (Gate.protectedMap c.map t)
    rw [Mode.count] at e
    rw [show 14912+n=19*9+(190+(19*760+(37+(37+(37+n))))) by omega]
    exact e

variable {x y : Row} {c : Card} {p : Pair} {s : Five.State} {u : Bool}

theorem retains (h : Held x (c.endTape y) (c.mode.image p)) :
    Held (drift x 10088 (-4653)) y (c.dest p) := by
  have a := Splice.Signal.mapRun (f:=c.map) (y:=Gate.tail (skew (skew (skew y)))) h
  rw [map,c.mode.distinct,frame] at a
  have q := triple (Gate.waitFor a)
  rw [more,more] at q
  exact q

theorem carries (c : Card) (p : Pair) :
    Carries ({c with bit:=c.mode.pin p} : Card).slot (c.mode.addr p) (c.dest p) := by
  intro x y h
  have a := Mode.header (m:=c.mode) (p:=p) (y:=c.endTape y) h
  have q := retains (c:=c) a.2.2
  rw [frame,more] at q
  exact q

end Card
end Rule30.Penta.Toll.Station
