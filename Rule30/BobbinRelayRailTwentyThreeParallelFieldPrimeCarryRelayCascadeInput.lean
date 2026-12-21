import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeLane
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadePins

/-!
Begin with an unscaled weighted score and compact inputs. All
remaining instructions are independent of the assignment, apart
from their own literal sites. The first physical decision appears
at a time fixed by the program shape alone.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

structure Header (α : Type) where
  formula : Tally.Program α
  pins : Positive.Plan α

namespace Header

def fee (h : Header α) := Head.age h.formula h.pins
def boundary (h : Header α) := Head.boundary h.formula h.pins
def point (h : Header α) : Point := ⟨h.boundary+width h.fee,origin h.fee⟩
def choice (h : Header α) (r : α → Bool) := decide (Flag.score r h.formula h.pins=0)
def feed (h : Header α) (r : α → Bool) (s : Tape) :=
  Head.source r h.formula h.pins (stock h.fee s)

theorem valid (h : Header α) : h.point.valid := by
  have q := Head.room h.formula h.pins
  simp only [Point.valid,point,boundary,origin,depth];omega

theorem budget (h : Header α) :
    h.point.wall≤18840+140956*Tally.work h.formula+2416*h.pins.length ∧
    h.point.tick≤12238+91440*Tally.work h.formula+1560*h.pins.length := by
  obtain ⟨g,q,-⟩ := Tally.estimates h.formula
  simp only [point,Point.tick,boundary,width,origin,cover,depth,
    fee,Head.boundary,Head.age,Flag.Stem.width,Flag.Stem.fee]
  omega

theorem lead (h : Header α) (r : α → Bool) (s : Tape) :
    drop (steps (h.feed r s) 2) h.boundary=fillTrace Switch.two (stock h.fee s) := by
  rw [feed,Flag.warm (n:=h.boundary) (Head.launch _ _ _ _).pulses (by
    have q := Head.depth h.formula h.pins;omega)]
  rw [boundary,(Head.shape _ _ _).endAt]

theorem tail (h : Header α) (r : α → Bool) (s : Tape) :
    drop (steps (h.feed r s) 2) h.point.wall=fillTrace Switch.two s := by
  rw [point,Rec.split,h.lead]
  exact (Patch.check (α:=α) h.fee).past r s

theorem wire (h : Header α) (i : Nat) (e : i<h.point.wall) :
    ∃p : Pin α,∀r s,steps (h.feed r s) 2 i=Positive.load r p := by
  by_cases l : i<h.boundary
  · obtain ⟨p,z⟩ := Head.positive h.formula h.pins i l
    exact ⟨p,fun r s => z r (stock h.fee s)⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  obtain ⟨p,z⟩ := (Patch.check (α:=α) h.fee).wire j (by unfold point at e;dsimp only at e;omega)
  exact ⟨p,fun r s => (congrFun (h.lead r s) j).trans (z r s)⟩

theorem start (h : Header α) (r : α → Bool) (s : Tape) :
    AtPoint (steps (steps (h.feed r (tape latch s)) 2) h.point.tick)
      h.point (h.choice r) s := by
  have n := h.valid.2
  rw [←steps_add,show 2+h.point.tick=12*h.point.age by unfold Point.tick;omega]
  have e := ready (j:=0) (k:=h.fee) (s:=tape latch s)
    (Head.room h.formula h.pins)
    (Head.launch r h.formula h.pins (stock h.fee (tape latch s)))
    (by rw [Nat.zero_add];exact (Head.shape r h.formula h.pins).endAt _)
  rw [Nat.zero_add,Nat.sub_zero] at e
  exact e

end Header

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
