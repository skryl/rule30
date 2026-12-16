import Rule30.PentaMatchDates
import Rule30.FlarePinVeto

namespace Rule30.Penta.Match
open Rotor.Front.Pair.Compass
open Queue (Panel)
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 4000000

open Queue.Flare

/-- The next anti-period gives the complement of the fourth head.
This appointment is common to both inputs. -/
theorem invert (b : Bool) :
    run (raw b) 129888 129849=(!run (raw b) 97120 97081) := by
  have f := q.stride (phase b+3035) (Veil.rank 3) 1
  rw [decide_eq_true (by decide : 1%2=1),Bool.xor_true] at f
  have g : q.tap (Veil.rank 3)= -39 := taps 3
  rw [g,show phase b+3035+2^(Veil.rank 3)*1=phase b+4059 by
    rw [Nat.add_assoc];rfl,←q.clock,←q.clock,Queue.Panel.after,Queue.Panel.after,stepSize] at f
  rw [actual]
  exact f

def installed (b : Bool) := Pin.connect (raw b) 129888 129849
theorem earlier (b : Bool) (u : Nat) (r : Int) (h : -39≤r) :
    run (installed b) u (r+↑u+Pin.shift 129888 129849)=Ruler.frame (raw b) u r :=
  Pin.original _ _ _ _ _ (by omega)

theorem delivered (b : Bool) :
    run (installed b) 129888 (Pin.place 129888)=(!b) := by
  rw [installed,Pin.reads,invert,same]

theorem fixed (b : Bool) : Column.detects (installed b) ↔ Halts CTS.next CTS.halted (initial b) := by
  rw [installed,Pin.detects,invert,same,halts]
  cases b <;> decide


theorem breaks (b : Bool) (u : Nat) :
    Column.Heartbeat.breaks (installed b) u ↔ b=false ∧ 8443155=u := by
  rw [installed,Pin.heard,invert,same,show Pin.due 129888=8443155 by decide +kernel]
  simp

theorem forever : Column.Heartbeat.intact (installed true) := by
  apply Pin.permanent
  rw [invert,same]
  rfl

theorem toggle (b : Bool) :
    Column.detects (DoubleRelay.Bobbin.Track.Quiet.Beam.veto
      (installed b) 129888 (Pin.place 129888)) ↔ b=true := by
  rw [installed,Pin.flipped,Pin.detects,invert,same]
  cases b <;> decide

end Rule30.Penta.Match
