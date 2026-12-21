import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateIssue
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeOrbit

/-!
Each generated control selects a block of signed arithmetic. At its end
another independent truth table classifies the resulting count, provided
that the net result is nonnegative.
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

/-- A signed program followed by a fresh score table. -/
structure Instruction (α : Type) where
  ops : Cascade.Block α
  table : Nat → Bool

namespace Instruction

def valid (w : Instruction α) (r : α → Bool) (b : Bool) := Cascade.legal r b w.ops
def output (w : Instruction α) (r : α → Bool) (b : Bool) :=
  w.table (min (Cascade.charge r b w.ops-w.ops.length) 12)
def advance (w : Instruction α) (p : Cascade.Point) : Cascade.Point :=
  ⟨p.wall+240+5850*w.ops.length+space (p.fee w.ops),origin (p.fee w.ops)⟩
def lag (w : Instruction α) (p : Cascade.Point) := 12*((w.advance p).age-(p.age+14))
def tapeAt (w : Instruction α) (p : Cascade.Point) (r : α → Bool) (s : Tape) :=
  Cascade.block r w.ops (stock w.table (p.fee w.ops) (tape latch s))

variable {p : Cascade.Point} {r : α → Bool} {w : Instruction α}

theorem growth (w : Instruction α) (p : Cascade.Point) :
    (w.advance p).age=10*p.age+5910+3340*w.ops.length ∧
    (w.advance p).wall=p.wall+109700+168*p.age+61962*w.ops.length := by
  simp only [advance,Cascade.Point.fee,origin,depth,space,cover];omega

theorem room (w : Instruction α) (p : Cascade.Point) : (w.advance p).valid := by
  have l := w.growth p
  unfold Cascade.Point.valid;omega

theorem time (e : p.valid) (w : Instruction α) :
    p.tick+(168+w.lag p)=(w.advance p).tick := by
  have l := e.2
  have g := (w.growth p).1
  unfold Cascade.Point.tick lag;omega

theorem execute (hn : 2≤p.wall) (e : w.valid r b)
    (h : Weight.State x (p.wall+240) 0 (label b))
    (f : drop x (p.wall+240)=Cascade.hold (p.age+14) (w.tapeAt p r s)) :
    Cascade.AtPoint (steps x (w.lag p)) (w.advance p) (w.output r b) s := by
  obtain ⟨g,q⟩ := Cascade.run r w.ops (by omega) h f
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le e
  rw [show 0+333*w.ops.length+Cascade.charge r b w.ops=334*w.ops.length+i by omega] at g
  rw [output,show Cascade.charge r b w.ops-w.ops.length=i by omega]
  exact ready w.table (by omega) g q

theorem walk (hn : 2≤p.wall) (h : Cascade.AtPoint x p b (w.tapeAt p r s)) (e : w.valid r b) :
    Cascade.AtPoint (steps x (168+w.lag p)) (w.advance p) (w.output r b) s := by
  obtain ⟨g,q⟩ := h.copy hn
  rw [steps_add]
  exact execute hn e g q

theorem force (hn : 2≤p.wall) (h : Cascade.AtPoint x p b (w.tapeAt p r s)) (e : w.valid r d) :
    Cascade.AtPoint (steps (paused x p.wall d) (159+w.lag p)) (w.advance p) (w.output r d) s := by
  obtain ⟨g,q⟩ := h.select hn d
  rw [steps_add]
  exact execute hn e g q

end Instruction

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
