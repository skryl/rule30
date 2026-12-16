import Rule30.CopperGuardThreadHistory
import Rule30.CopperGuardThreadWrites

/-!
An exact all-time alarm on both members of every pair, the same
receiver history through the due tick, and a causal one-bit veto.
-/
namespace Rule30.Copper.GuardThread
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardBatch (zeros rep copies plainJoin)
open Siren (plain packet Tape)

open Queue.Tower.Sentry.Canal (Lower)
open Queue.Tower.Sentry.Canal.Repetition (Failed)

def edited (s j : Nat) (b : Bool) := (rig s).edited (input s j b)

variable (s j : Nat) (h : j≤s)
include h

theorem bit (b : Bool) : (rig s).bit (input s j b)=b := latch s j h b

theorem capture (b : Bool) : (rig s).scene (input s j b) (rig s).origin=b := by
  rw [Rail.capture,bit _ _ h]

theorem exactAlarm (b : Bool) :
    Watched.alarm.eventually (row s j b) ↔ Halts CTS.next tag.marked (start s j b) := by
  rw [row,Rail.exactAlarm,bit _ _ h,marked _ _ h]

theorem broken (b : Bool) :
    Failed (run (row s j b)) 0 ↔ Halts CTS.next tag.marked (start s j b) := by
  rw [row,Rail.broken,bit _ _ h,marked _ _ h]

theorem report : Watched.Control.First (row s j false) (rig s).due :=
  (rig s).report _ (bit s j h false)

theorem quietForever (t : Nat) : ¬Watched.alarm.fires (run (row s j true) t) :=
  (rig s).quietForever _ (bit s j h true) t

omit h in
theorem uniform (b : Bool) (t : Nat) (l : t≤(rig s).due) :
    Lower (run (row s j b) t) 0 (GuardCompact.base (rig s).lodge+t) :=
  (rig s).uniform (input s j b) _ l

theorem veto (t : Nat) : ¬Watched.alarm.fires (edited s j false t) :=
  (rig s).veto _ (bit s j h false) t

theorem ignite :
    Watched.alarm.fires (edited s j true (rig s).due) ∧
      ∀ t<(rig s).due, ¬Watched.alarm.fires (edited s j true t) :=
  (rig s).ignite _ (bit s j h true)

end Rule30.Copper.GuardThread
