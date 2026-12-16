import Rule30.CompassBellApertureSevenSoundPortRivetReefClock

/-! The result is used by an actual queue on the same orbit.
Site −2 stores the high seven ticks after the command. Six
ticks later the generated bit is read as head at site −6. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reef
open Meter.Thirteen

structure Write (x : Row) (b : Bool) : Prop where
  command : Single (run x 3) true
  value : run x 3 1=b
  store : Meter.Stored (run x 10) (!b)
  pin : run x 10 (-2)=(!b)
  tail : Pair (run x 10) (!b)
  head : Single (run x 16) (!b)
  moved : run x 16 (-6)=(!b)

variable {x : Row} {b : Bool}

theorem Ready.store (h : Ready x) : Meter.Stored (run x 10) (!read x) := by
  cases g : read x with
  | false =>
    have v := ((h.next g).1.1 10 (by decide)).1
    exact Meter.pairHigh (v.phase (by decide))
  | true =>
    have v : Fire (run x 3) := ⟨h.admit.1,h.output.trans g⟩
    rw [show 10=3+7 by decide,run_add]
    exact v.write

theorem stored (h : Meter.Stored x b) : x (-2)=b :=
  (h.2 38 (by decide)).symm.trans (by cases b <;> decide)

theorem head (h : Single x b) : x (-6)=b := by
  have d := h.1
  simp only [tape,Meter.bits] at d
  split at d
  · split at d <;> simp_all
  contradiction

theorem Ready.write (h : Ready x) : Write x (read x) := by
  have e := reread h.store
  rw [←run_add] at e
  exact ⟨singleton h.admit.1,h.output,h.store,stored h.store,paired h.store,e,head e⟩

theorem Write.controls (h : Write x b) (u : Bool) :
    let y := Tower.trial (run x 10) (-2) u
    Pair y u ∧ Single (run y 6) u ∧ run y 6 (-6)=u := by
  obtain ⟨a,e⟩ := Meter.Thirteen.controls h.store u
  exact ⟨a,e,Reef.head e⟩

theorem Ready.empty (h : Ready x) : tape (run x 23)=[] ↔ read x=true := by
  cases g : read x with
  | false =>
    have m := (h.next g).2.toReady.write.tail.1
    rw [←run_add] at m
    rw [show 23=13+10 by decide,m]
    simp
  | true =>
    have u := h.store
    rw [g] at u
    exact iff_of_true (by rw [show 23=10+13 by decide,run_add];exact emptied u) rfl

end Reef

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
