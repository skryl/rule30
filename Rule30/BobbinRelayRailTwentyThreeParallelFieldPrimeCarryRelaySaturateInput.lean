import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturatePatch

/-!
Start from an unscaled weighted formula score plus literal count inputs. The first decision takes linear space and time in the compiled header size.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Weight.Range.Twelve (device)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

structure Reader (α : Type) where
  head : Cascade.Header α
  table : Nat → Bool

namespace Reader

def score (h : Reader α) (r : α → Bool) := Flag.score r h.head.formula h.head.pins
def choice (h : Reader α) (r : α → Bool) := h.table (min (h.score r) 12)
def point (h : Reader α) : Cascade.Point := ⟨h.head.boundary+space h.head.fee,origin h.head.fee⟩
def feed (h : Reader α) (r : α → Bool) (s : Tape) :=
  Cascade.Head.source r h.head.formula h.head.pins (stock h.table h.head.fee s)

theorem valid (h : Reader α) : h.point.valid := by
  have q := Cascade.Head.room h.head.formula h.head.pins
  simp only [Cascade.Point.valid,point,Cascade.Header.boundary,origin,depth];omega

theorem budget (h : Reader α) :
    h.point.wall≤45160+58660*Tally.work h.head.formula+1012*h.head.pins.length ∧
    h.point.tick≤27922+36576*Tally.work h.head.formula+624*h.head.pins.length := by
  obtain ⟨g,q,-⟩ := Tally.estimates h.head.formula
  simp only [point,Cascade.Point.tick,Cascade.Header.boundary,space,origin,cover,depth,
    Cascade.Header.fee,Cascade.Head.boundary,Cascade.Head.age,Flag.Stem.width,Flag.Stem.fee]
  omega

theorem lead (h : Reader α) (r : α → Bool) (s : Tape) :
    drop (steps (h.feed r s) 2) h.head.boundary=fillTrace Switch.two (stock h.table h.head.fee s) := by
  rw [feed,Flag.warm (n:=h.head.boundary) (Cascade.Head.launch _ _ _ _).pulses (by
    have q := Cascade.Head.depth h.head.formula h.head.pins;omega)]
  rw [Cascade.Header.boundary,(Cascade.Head.shape _ _ _).endAt]

theorem tail (h : Reader α) (r : α → Bool) (s : Tape) :
    drop (steps (h.feed r s) 2) h.point.wall=fillTrace Switch.two s := by
  rw [point,Rec.split,h.lead]
  exact (patch (α:=α) h.table h.head.fee).past r s

theorem wire (h : Reader α) (i : Nat) (e : i<h.point.wall) :
    ∃p : Pin α,∀r s,steps (h.feed r s) 2 i=Positive.load r p := by
  by_cases l : i<h.head.boundary
  · obtain ⟨p,z⟩ := Cascade.Head.positive h.head.formula h.head.pins i l
    exact ⟨p,fun r s => z r (stock h.table h.head.fee s)⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  obtain ⟨p,z⟩ := (patch (α:=α) h.table h.head.fee).wire j (by unfold point at e;dsimp only at e;omega)
  exact ⟨p,fun r s => (congrFun (h.lead r s) j).trans (z r s)⟩

theorem start (h : Reader α) (r : α → Bool) (s : Tape) :
    Cascade.AtPoint (steps (steps (h.feed r (tape latch s)) 2) h.point.tick)
      h.point (h.choice r) s := by
  have n := h.valid.2
  rw [←steps_add,show 2+h.point.tick=12*h.point.age by unfold Cascade.Point.tick;omega]
  have e := ready (b:=false) (j:=0) (k:=h.head.fee) (s:=tape latch s) h.table
    (Cascade.Head.room h.head.formula h.head.pins)
    (Cascade.Head.launch r h.head.formula h.head.pins (stock h.table h.head.fee (tape latch s)))
    (by rw [Nat.zero_add];exact (Cascade.Head.shape r h.head.formula h.head.pins).endAt _)
  rw [Nat.zero_add,Nat.sub_zero] at e
  exact e

end Reader

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
