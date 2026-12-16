import Rule30.PentaTempoMark
import Rule30.PentaContactFamily

/-! Route a generated mark to a site-two heartbeat instead of the
empty sample. Only the chosen raw date and source determine the
preparation. There is no encoder argument for the mark bit. -/
namespace Rule30.Penta.Contact
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (Word line)
open Tempo (Here cost)
set_option Elab.async false

variable (c p : CTS.Program) (w : Word) (n : Nat)

def lead := Pin.connect (Observer.row c w) (Observer.headDate c p w n) (Observer.headSite c p w n)

theorem lead_iff : Column.detects (lead c p w n) ↔ (line p w n).head?=some true :=
  (Pin.detects ..).trans (Observer.actualHead ..)

theorem lead_read : run (lead c p w n) (Observer.headDate c p w n)
    (Pin.place (Observer.headDate c p w n))=true ↔ (line p w n).head?=some true := by
  rw [lead,Pin.reads]
  exact Observer.actualHead ..

theorem lead_pulse (u : Nat) :
    Column.Heartbeat.breaks (lead c p w n) u ↔
      (line p w n).head?=some true ∧ Pin.due (Observer.headDate c p w n)=u :=
  (Pin.heard ..).trans (and_congr_left' (Observer.actualHead ..))

variable {P u v : Tape} {B : Nat} {b : Bool} {r : Digit} {w : Word}

theorem mark (h : Here P w 0 (u++v) B)
    (g : ∃a,u=a++(0::Penta.shift r 0)) (hr : r=0 ∨ r=3) :
    Column.detects (lead c (Binary.source P) w (B+cost P u-5)) ↔ r=0 := by
  rw [lead_iff,h.mark g hr];simp

theorem beat (h : Here P w 0 (u++v) B)
    (g : ∃a,u=a++(0::Penta.shift 3 0)++(if b then [] else List.replicate 5 3)) :
    Column.detects (lead c (Binary.source P) w (B+cost P u-7)) ↔ b=true := by
  rw [lead_iff,h.beat g];simp

end Rule30.Penta.Contact
