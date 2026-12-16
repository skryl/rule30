import Rule30.CopperGuardThreadTiming
import Rule30.CopperDuoTime
import Rule30.CopperGuardThreadGate
/-!
An exact moving boundary for the within-pair distinction, at
all ticks. Equally long encoded words with one differing bit
share every launch time through their first different command.
-/
namespace Rule30.Copper.GuardThread
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardBatch (zeros rep copies plainJoin)
open Siren (plain packet Tape)

def boundary (s j t : Nat) :=
  (rig s).clock.tap (line j)-(rig s).station+↑t

variable (s j : Nat)

theorem timingPair (i : Nat) (a : i≤4*choice j) :
    tick s j false i=tick s j true i := by
  obtain ⟨u,v,e,f⟩ := oneEncoded s j
  rw [tick,tick,f,f]
  unfold Rail.tick Rail.stamp
  exact congrArg ((rig s).stride*·) (Duo.shared (rig s).prog u ((!false)::v) ((!true)::v) i (by omega) rfl)

variable (h : j≤s)
include h

theorem border (t : Nat) :
    Rightmost (run (row s j false) t) (run (row s j true) t) (boundary s j t) := by
  have f : line j≤(rig s).K+1 := by
    have := bound s j false h
    change line j≤rank s+1
    unfold order at *;omega
  exact (rig s).eastern _ (line j) f (changed s j) t

theorem common (i : Nat) (a : i<4*choice j) (d : Nat) :
    (rig s).sample (input s j false) i d=(rig s).sample (input s j true) i d := by
  have e := timingPair s j i (by omega)
  have p := (rig s).clock.decreasing (show i+1<line j by unfold line;omega)
  change run (row s j false) (tick s j false i+d)
    ((rig s).emitter i (tick s j false i+d))=run (row s j true) (tick s j true i+d)
      ((rig s).emitter i (tick s j true i+d))
  rw [e]
  exact (border s j h _).2 _ (by unfold boundary Rail.emitter;omega)

theorem diverge (d : Nat) :
    (rig s).sample (input s j false) (4*choice j) d≠
      (rig s).sample (input s j true) (4*choice j) d := by
  let i := 4*choice j
  change run (row s j false) (tick s j false i+d)
    ((rig s).emitter i (tick s j false i+d))≠run (row s j true) (tick s j true i+d)
      ((rig s).emitter i (tick s j true i+d))
  rw [timingPair _ _ _ (Nat.le_refl _)]
  exact (border s j h _).1

end Rule30.Copper.GuardThread
