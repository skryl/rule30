import Rule30.LampStopOctaveMeterStreamRoute

/-!
The final comparison sees the integer after all ordinary jobs and
all intermediate comparisons. Its detector has no timer. The pulse
can arrive carrying any of the three recognized gateway states.
-/
namespace Rule30.LampStop.Octave.Meter.Stream
open HiddenFollow.Phase
open Wander (Cmd space time value)
open Tally (mark)

def plate (A B : Nat) (u : List Event) :=
  terminal (port A B u) (cutoff A B u) (tape B u)

abbrev Installed (x : Row) (A B : Nat) (u : List Event) :=
  Receiver x (port A B u) (cutoff A B u) (tape B u)

structure Active (x : Row) (A B X : Nat) (d : Bool) (u : List Event) : Prop where
  receiver : Installed x A B u
  limit : X≤B
  pulse : ∃o t,Bridge.Arrival x (port A B u) 24 o t ∧
    t+mark o=base A B X ∧ Tap.value o=d

variable {x : Row} {A B X : Nat} {u : List Event} {d : Bool}

theorem installed (west : ∀i,i<port A B u → x i=plate A B u i)
    (east : 16<port A B u) : Installed x A B u := ⟨west,align A B u,east⟩

theorem enough (h : A≤4400+10489*u.length) : 16<port A B u := by
  have k := inside (size B u) u
  unfold port
  omega

theorem Active.positive (h : Active x A B X d u) (e : 0<level d X u) :
    first x (alarmAt A B u (level d X u)) := by
  obtain ⟨a,b,c⟩ := reach_cost A B X u h.limit d e
  obtain ⟨o,t,r,s,p⟩ := h.pulse
  exact h.receiver.hit r (part B u _ e) (by rw [p,s];exact a) b (by rw [p];exact c)

theorem Active.negative (h : Active x A B X d u) (e : level d X u≤0) (n : Nat) :
    ¬detector.fires (run x n) := by
  have z := finish A B X u h.limit d
  obtain ⟨o,t,r,s,p⟩ := h.pulse
  apply h.receiver.reject r _ _ n
  · rw [s,p]
    omega
  rw [p]
  exact (full d B u).2.2

theorem Active.alarm (h : Active x A B X d u) : detector.eventually x ↔ 0<level d X u := by
  constructor
  · rintro ⟨t,f⟩
    exact Int.lt_of_not_ge (fun e => h.negative e t f)
  exact fun e => ⟨_,(h.positive e).1⟩

end Rule30.LampStop.Octave.Meter.Stream
