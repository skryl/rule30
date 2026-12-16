import Rule30.CompassBellApertureSevenSoundPortRivetRepriseRun
import Rule30.CompassBellApertureSevenSoundPortRivetRepriseSignal

/-! One panel accepts a live recycled copy after ignoring at
least one prior flag. The reference used for the aperture sees
the prefix and requested ordinal, never the control symbol. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise
open Compass.Pulse (Word)
open Flare.Focus

variable (w : Word) (k n : Nat)

def slot : Panel where
  prog := prog
  j := 3*copyAt w k
  z := address w
  u := Queue.launch (3*copyAt w k) (true::rest k)-Queue.launch 0 (tape w true)
  n := n

def date := (slot w k n).time
def site := (slot w k n).stop
def board (b : Bool) := (slot w k n).row (tape w b)
def clock (b : Bool) := (slot w k n).clock (tape w b)
def elapsed (b : Bool) := Path.elapsed prog (tape w b)
def tick (b : Bool) (i : Nat) := (slot w k n).top.period*elapsed w b i
def edited (b : Bool) := Pin.change (board w k n b) (site w k n) (date w k n)

theorem addressLE : (slot w k n).z≤(slot w k n).j := by
  change address w≤3*copyAt w k
  unfold address copyAt stage
  omega

theorem launchTime : (slot w k n).u=elapsed w true (copyAt w k) := by
  rw [elapsed,Path.elapsed,Path.state]
  change _=Queue.launch _ (Siren.after (start w true) (copyAt w k)).tape-_
  rw [retry]
  rfl

theorem onTime : Queue.launch 0 (tape w true)+(slot w k n).u=
    Queue.launch (slot w k n).j (true::rest k) := by
  have g := (Path.reaches (live w true (copyAt w k))).2
  change _=Queue.launch _ (Siren.after (start w true) (copyAt w k)).tape at g
  rw [retry] at g
  rw [launchTime]
  exact g

theorem offTime : Queue.launch 0 (tape w false)+(slot w k n).u+gap (slot w k n).z=
    Queue.launch (slot w k n).j (true::rest k) := by
  rw [←onTime,show (slot w k n).z=address w from rfl,←offset]
  omega

theorem contact : tick w k n true (copyAt w k)=date w k n := by
  rw [date,Panel.time,launchTime,tick]

theorem signal (b : Bool) : run (board w k n b) (date w k n) (site w k n)=b := by
  cases b
  · exact (slot w k n).early (addressLE w k n) (offTime w k n)
  exact (slot w k n).head (addressLE w k n) (onTime w k n)

theorem decision (b : Bool) :
    Pin.Verdict (run (board w k n b)) (date w k n) n b ∧
    Pin.Verdict (edited w k n b) (date w k n) n (!b) :=
  (slot w k n).decision _ (signal w k n b)

theorem active :
    Pin.Ring (run (board w k n true)) (date w k n) n ∧ Pin.Rest (edited w k n true) :=
  decision w k n true

theorem quiet :
    Pin.Rest (run (board w k n false)) ∧ Pin.Ring (edited w k n false) (date w k n) n :=
  decision w k n false

theorem exact (b : Bool) :
    let p := Halts CTS.next source.marked (CTS.initial source.prog (input w b))
    (Sound.alarmBit.eventually (board w k n b) ↔ p) ∧
      ((∃i,Meter.Thirteen.alarm (run (board w k n b)) i) ↔ p) := by
  obtain ⟨h,u⟩ := (decision w k n b).1.exact
  exact ⟨h.trans (halts w b).symm,u.trans (halts w b).symm⟩

theorem bounded (b : Bool) :
    Lower (board w k n b) (533*↑(n+1:Nat)) 8 ∧
      ∀i>(slot w k n).root+↑(Fast.raw prog).length+1,board w k n b i=false :=
  (slot w k n).finite _

end Reprise

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
