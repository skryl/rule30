import Rule30.CopperGuardBobbinRail

/-!
An exact local alarm for the raw five-rule source on arbitrarily
many X⁵/Y⁵ choices. No alarm timing or running simulation enters
the detector. The receiver hardware has one opportunity per
width. An edited run is used only in causal diagnostics.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

open GuardThread (Rail)
open Queue.Tower.Sentry.Canal (Lower)
open Queue.Tower.Sentry.Canal.Repetition (Failed)

def start (w : Word) := CTS.initial source (code w)
def edited (w : Word) := (rig w.length).edited (code w)

variable (w : Word)

theorem empties : Halts CTS.next CTS.halted (start w) ↔ true∉w := exact w

theorem capture :
    run (row w) (T w.length) (rig w.length).origin=false ↔ true∉w := by
  change (rig w.length).scene (code w) (rig w.length).origin=false ↔ _
  rw [Rail.capture,calibrated,exact]

theorem exactAlarm :
    Watched.alarm.eventually (row w) ↔ Halts CTS.next CTS.halted (start w) := by
  rw [row,Rail.exactAlarm,calibrated]
  rfl

theorem broken :
    Failed (run (row w)) 0 ↔ Halts CTS.next CTS.halted (start w) := by
  rw [row,Rail.broken,calibrated]
  rfl

theorem high (h : true∈w) : (rig w.length).bit (code w)=true := by
  cases e : (rig w.length).bit (code w)
  · exact False.elim ((exact w).mp ((calibrated w).mp e) h)
  rfl

theorem low (h : true∉w) : (rig w.length).bit (code w)=false :=
  (calibrated w).mpr ((exact w).mpr h)

theorem report (h : true∉w) : Watched.Control.First (row w) (rig w.length).due :=
  (rig w.length).report _ (low w h)

theorem quietForever (h : true∈w) (t : Nat) : ¬Watched.alarm.fires (run (row w) t) :=
  (rig w.length).quietForever _ (high w h) t

theorem uniform (t : Nat) (l : t≤(rig w.length).due) :
    Lower (run (row w) t) 0 (GuardCompact.base (rig w.length).lodge+t) :=
  (rig w.length).uniform (code w) _ l

theorem same (v : Word) (e : v.length=w.length) (t : Nat) (l : t≤(rig w.length).due)
    (i : Nat) : run (row v) t (0-↑i)=run (row w) t (0-↑i) := by
  rw [uniform v t (e.symm ▸ l) i,uniform w t l i,e]

theorem veto (h : true∉w) (t : Nat) : ¬Watched.alarm.fires (edited w t) :=
  (rig w.length).veto _ (low w h) t

theorem ignite (h : true∈w) :
    Watched.alarm.fires (edited w (rig w.length).due) ∧
      ∀ t<(rig w.length).due, ¬Watched.alarm.fires (edited w t) :=
  (rig w.length).ignite _ (high w h)

end Rule30.Copper.GuardBobbin
