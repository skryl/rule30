import Rule30.PentaMatchTide

/-! A source-only check at a candidate date suffices. It says nothing
about the large receiver row or the alarm. In particular a late flip
at the moving singleton must also switch the stationary sample. -/
namespace Rule30.Penta.Match.Tide
open Rotor.Front.Pair.Compass
open Queue (Panel)
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 800000
open Queue.Flare
open DoubleRelay.Bobbin.Track
variable {t : Nat}

def switched (t : Nat) (b : Bool) := Tidepool.patch (data b) t 97120 10 97128

theorem intervention (t : Nat) (b : Bool) :
    switched t b=run (Quiet.Beam.veto (row t b) 97120 (97081+shift t)) 10 := by
  rw [switched,Tidepool.patch,row,
    show 97128+Pin.shift t 6=97081+shift t by unfold Pin.shift shift Tidepool.start;omega]

structure Checks (t : Nat) : Prop where
  natural : ∀b,Tidepool.sample (data b) t=(!b)
  toggled : ∀b,Tidepool.edited (data b) t 97120 97128=b

theorem original (l : Tidepool.Opens t) (h : Checks t) (b : Bool) :
    Column.detects (row t b) ↔ Halts CTS.next CTS.halted (initial b) := by
  rw [row,Tidepool.detects _ l,h.natural,halts]
  simp

theorem alarm (g : Tidepool.Recovery t 97120 10 97128) (h : Checks t) (b : Bool) :
    Column.detects (switched t b) ↔ ¬Column.detects (row t b) := by
  rw [switched,g.alarm,h.toggled,original g.slot h,halts]
  simp

theorem heard (l : Tidepool.Opens t) (h : Checks t) (b : Bool) (v : Nat) :
    Column.Heartbeat.breaks (row t b) v ↔ b=false ∧ Pin.due t=v := by
  rw [row,Tidepool.heard _ l,h.natural]
  simp

theorem changed (g : Tidepool.Recovery t 97120 10 97128) (h : Checks t) (b : Bool) (v : Nat) :
    Column.Heartbeat.breaks (switched t b) v ↔ b=true ∧ Pin.due t=97130+v := by
  rw [switched,g.heard,h.toggled]

theorem quiet (l : Tidepool.Opens t) (h : Checks t) :
    ∀v,run (row t true) v 2=Column.Heartbeat.high 0 v :=
  Tidepool.forever l (h.natural true)

theorem muted (g : Tidepool.Recovery t 97120 10 97128) (h : Checks t) :
    ∀v,run (switched t false) v 2=Column.Heartbeat.high 0 v :=
  g.forever (h.toggled false)

theorem date : Tidepool.Recovery 500491 97120 10 97128 := by
  constructor
  · unfold Tidepool.Opens
    decide
  all_goals decide

theorem measures : Tidepool.start 500491=16015978 ∧
    97081+shift 500491=16113098 ∧ Pin.due 500491=32532440 := by decide +kernel

theorem dual (h : Checks 500491) (b : Bool) :
    (Column.detects (row 500491 b) ↔ Halts CTS.next CTS.halted (initial b)) ∧
    (Column.detects (switched 500491 b) ↔ ¬Column.detects (row 500491 b)) ∧
    (∀v, Column.Heartbeat.breaks (row 500491 b) v ↔ b=false ∧ 32532440=v) ∧
    (∀v, Column.Heartbeat.breaks (switched 500491 b) v ↔ b=true ∧ 32532440=97130+v) := by
  rw [←measures.2.2]
  exact ⟨original date.slot h b,alarm date h b,heard date.slot h b,changed date h b⟩

end Rule30.Penta.Match.Tide
