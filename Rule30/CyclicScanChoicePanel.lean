import Rule30.CyclicScanChoicePath
import Rule30.CyclicScanChoiceSource
import Rule30.CyclicScanCanalFIFO

/-! A direct stationary OR with an active-low second operand.
The first input preempts the other one by one complete Meter lap.
The early path tolerates arbitrary material from site d+31 onwards. -/
namespace Rule30.CyclicScan.Choice
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

open Packet (Has)
def word (b : Bool) := if b then 0x1810f0c7 else Coupler.stock
def Face (x : Row) (d : Int) (b : Bool) :=
  Lower x d 4 ∧ Has x (d+1) 30 (word b)

variable {x : Row} {d : Int} {b : Bool}

theorem Face.real (h : Face x d b) : x (d+14)=b := by
  rw [show d+14=d+1+↑(13:Nat) by omega,←h.2 _ (by decide)]
  cases b <;> decide

theorem Face.normal (h : Face x d false) : Coupler.Panel x d := h

set_option maxRecDepth 4096 in
theorem Face.fast (h : Face x d true) :
    Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.trace x (d-41) 5 175 ∧
    Pulse (run x 175) (d-41) := by
  have bits : ∀ i : Fin 71, (initial.val 24).testBit i.val=
      if i.val<41 then ground 4 (40-i.val) else (word true).testBit (i.val-41) := by
    decide +kernel
  have p : initial.holds x (d-41) := by
    refine ⟨24,by decide,?_⟩
    intro i hi
    change i<71 at hi
    have u := bits ⟨i,hi⟩
    dsimp only at u
    rw [u]
    split
    · rw [show d-41+1+↑i=d-↑(40-i:Nat) by omega,h.1]
    rw [show d-41+1+↑i=d+1+↑(i-41:Nat) by omega,h.2 _ (by omega)]
  have g := verified h.1.west p checked
  rw [show path.length=175 by decide] at g
  exact ⟨g.1,g.1.2.phase (by decide),g.2⟩

def delay (b : Bool) := if b then 46 else 72

theorem Face.transmit (h : Face x d b) (u : b=true ∨ x (d+31)=false)
    (n : Nat) (l : 0<n) :
    First x (d-41*↑n) (delay b+129*n) ∧ Pulse (run x (delay b+129*n)) (d-41*↑n) := by
  cases b with
  | false => exact h.normal.send (u.resolve_left (by decide)) n
  | true =>
    have p := deliver h.fast.1 h.fast.2 (n-1)
    rw [show d-41-41*↑(n-1:Nat)=d-41*↑n by omega,
      show 175+129*(n-1)=delay true+129*n by unfold delay;simp;omega] at p
    exact p

end Rule30.CyclicScan.Choice
