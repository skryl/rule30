import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeBlock

/-!
One stage consumes the previous control at a fixed cell and
computes a new signed sum. At the next stage the fresh control is
high exactly for a zero sum. Both scheduled dates are independent
of all data and also apply after a single forced choice.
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

structure Point where
  wall : Nat
  age : Nat

def Point.fee (p : Point) (w : Block α) := p.age+14+334*w.length
def Point.advance (p : Point) (w : Block α) : Point :=
  ⟨p.wall+240+5850*w.length+width (p.fee w),origin (p.fee w)⟩
def Point.lag (p : Point) (w : Block α) := 12*((p.advance w).age-(p.age+14))
def Point.step (p : Point) (r : α → Bool) (w : Block α) (s : Tape) :=
  block r w (stock (p.fee w) (tape latch s))

abbrev AtPoint (x : Tape) (p : Point) (b : Bool) (s : Tape) :=
  Signal x p.wall p.age b (tape latch s)

variable {p : Point} {r : α → Bool} {w : Block α}

theorem advance (hn : 2≤p.wall) (e : legal r b w)
    (h : Weight.State x (p.wall+240) 0 (label b))
    (f : drop x (p.wall+240)=hold (p.age+14) (p.step r w s)) :
    AtPoint (steps x (p.lag w)) (p.advance w) (output r b w) s := by
  obtain ⟨g,q⟩ := run r w (by omega) h f
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le e
  rw [show 0+333*w.length+charge r b w=334*w.length+i by omega] at g
  have z : output r b w=decide (i=0) := by
    unfold output
    by_cases l : i=0
    · rw [decide_eq_true (by omega : charge r b w=w.length),decide_eq_true l]
    rw [decide_eq_false (by omega : charge r b w≠w.length),decide_eq_false l]
  rw [z]
  exact ready (by omega) g q

theorem AtPoint.force (hn : 2≤p.wall) (h : AtPoint x p b (p.step r w s))
    (e : legal r d w) :
    AtPoint (steps (paused x p.wall d) (159+p.lag w)) (p.advance w) (output r d w) s := by
  obtain ⟨g,q⟩ := h.select hn d
  rw [steps_add]
  exact advance hn e g q

theorem AtPoint.walk (hn : 2≤p.wall) (h : AtPoint x p b (p.step r w s))
    (e : legal r b w) :
    AtPoint (steps x (168+p.lag w)) (p.advance w) (output r b w) s := by
  obtain ⟨g,q⟩ := h.copy hn
  rw [steps_add]
  exact advance hn e g q

theorem Point.room (p : Point) (w : Block α) : 2≤(p.advance w).wall := by
  simp only [Point.advance];omega

theorem Point.growth (p : Point) (w : Block α) :
    (p.advance w).age=10*p.age+1150+3340*w.length ∧
    (p.advance w).wall=p.wall+21228+168*p.age+61962*w.length := by
  simp only [advance,fee,origin,depth,width,cover];omega

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
