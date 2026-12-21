import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeSignal

/-!
The zero decision passes one literal cell. Following the physical
latch for 168 ticks starts a fresh count, including when a separate
experiment has forced the cell once on tick nine.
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

theorem Signal.control (h : Signal x n j b (tape latch s)) : steps x 9 (n+10)=b := by
  have e := h.suffix
  rw [hold,Weight.waiting] at e
  exact Command.bit h.mark e

theorem Signal.select (hn : 2≤n) (h : Signal x n j b (tape latch s)) (d : Bool) :
    Weight.State (steps (paused x n d) 159) (n+240) 0 (label d) ∧
      drop (steps (paused x n d) 159) (n+240)=hold (j+14) s := by
  have e := h.suffix
  rw [hold,Weight.waiting] at e
  obtain ⟨g,p⟩ := Command.relay hn h.mark e d
  rw [←hold,←hold,total] at p
  exact ⟨⟨rfl,g⟩,p⟩

theorem Signal.copy (hn : 2≤n) (h : Signal x n j b (tape latch s)) :
    Weight.State (steps x 168) (n+240) 0 (label b) ∧
      drop (steps x 168) (n+240)=hold (j+14) s := by
  have e := h.suffix
  rw [hold,Weight.waiting] at e
  have q := h.select hn b
  rw [Command.same h.mark e,←steps_add] at q
  exact q

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
