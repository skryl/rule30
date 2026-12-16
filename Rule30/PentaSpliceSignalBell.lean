import Rule30.PentaSpliceSignalRead

/-! No cursor, raw schedule or cutoff is required to recognize
the answer. Watch site 2 from tick zero for a missing beat. -/
namespace Rule30.Penta.Splice.Signal
open Rule30.Two.Feedback.Five (Held packet)
open Rotor.Front.Pair.Compass.Queue.Flare
open Chime (Source)
open Bell (focus translate)
set_option Elab.async false
variable {x : Row} {u : Source} {s : Option Bool}

def delay (u : Source) := Bell.delay (periods u)
def port (u : Source) := Bell.port (periods u)
def due (u : Source) := Bell.due (periods u)

theorem sendFrom (h : Bench (run x (195*(2*u.r))) u (2*u.r) s) :
    Pin.Port (run x (delay u)) (port u) ∧ run x (delay u) (port u)=s.isNone := by
  have q := finish h
  rw [←run_add,show 195*(2*u.r)+130=65*periods u by unfold periods;omega] at q
  exact Bell.finish q

theorem send (u : Source) (d : Bool) :
    Pin.Port (run (row u d) (delay u)) (port u) ∧
    run (row u d) (delay u) (port u)=(live u d (2*u.r)).isNone :=
  sendFrom (reached u d _ (Nat.le_refl _))

theorem record (u : Source) (d : Bool) :
    Pin.Passage.Verdict (fun t => run (row u d) t 2) (live u d (2*u.r)).isNone (due u) := by
  obtain ⟨p,q⟩ := send u d
  rw [←q]
  exact Pin.Passage.record p (Pin.ready _)

theorem detects (u : Source) (d : Bool) :
    Column.detects (row u d) ↔ Halts CTS.next CTS.halted (u.start d) :=
  (record u d).detects.trans (complete u d)

theorem stationary (u : Source) (d : Bool) (t : Nat) :
    Column.Heartbeat.breaks (row u d) t ↔
      Halts CTS.next CTS.halted (u.start d) ∧ due u=t := by
  have e := send u d
  have q := (Pin.ready _).ready e.1
  rw [←complete]
  constructor
  · intro l
    have g := (Column.Heartbeat.first_miss q).mp l
    have z := (record u d).detects.mp ((Column.equivalence q).mpr g.rings)
    exact ⟨z,by
      have h := (Pin.trigger (Pin.ready _) e.1 (e.2.trans z)).unique g
      unfold due Bell.due Pin.due port Bell.port delay at *
      omega⟩
  rintro ⟨z,rfl⟩
  exact (Pin.arrival (Pin.ready _) e.1 (e.2.trans z)).2

theorem exterior (u : Source) (d : Bool) (i : Int) (l : i<13) :
    row u d i=Rotor.Front.Pair.Compass.Queue.Flare.bit (38+i) := by
  have q := (Pin.ready _).exterior (send u d).1 (Nat.zero_le _) i l
  rwa [show (51:Int)+39*↑(0:Nat)+(i-13)=38+i by omega] at q

theorem finite (u : Source) (d : Bool) (i : Int) (l : spot u 0+7<i) :
    row u d i=false := by
  simp only [row,if_neg (by omega : ¬i-spot u 0<0),
    if_neg (by omega : ¬i-spot u 0<8)]

end Rule30.Penta.Splice.Signal
