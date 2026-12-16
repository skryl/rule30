import Rule30.CompassQueueFlareDriftMeetVeto

/-! A single change to any earlier low pin launches a report at that pin's own date, on quiet and on later-reporting runs. No change to the western receiver is needed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t : Nat}

def steps (q i : Nat) := 45+66*q+44*i

theorem launch (h : Contact (localRow x q i) true) :
    Wave (changedRow x q i) (site (steps q i)) 4 := by
  have c := Cut.forcedWave h true
  rw [←near,show Cut.lag true=4 by decide,Wave,Band,slideWord] at c
  rw [Wave,show center (site (steps q i)) 4=center (site 0) 4+offset q i by
    unfold center site steps offset;omega]
  refine ⟨?_,c.2⟩
  intro j b
  have z := c.1 (j-offset q i) (by omega)
  rw [slide,Int.sub_add_cancel] at z
  rw [z];congr 1;omega

theorem force (h : Contact (localRow x q i) true)
    (g : ∀t<trial i,trace x 2 t=clock t) :
    Hit (after x q i) (endTime (q+i)) := by
  have a := launch h
  have z : clock (endTime (q+i))=true ∧ clock (endTime (q+i)-1)=false := by
    rw [clock,clock,same (i:=40+39*↑(endTime (q+i))) (j:=40+39*50) (by unfold endTime;omega),
      same (i:=40+39*↑(endTime (q+i)-1:Nat)) (j:=40+39*49) (by unfold endTime;omega)]
    decide
  have d (t : Nat) :
      after x q i (trial i+t)=run (changedRow x q i) t 2 := by
    rw [after,splice,if_neg (by omega),Nat.add_sub_cancel_left,trace]
  refine ⟨?_,?_,z.1,by unfold endTime;omega,z.2⟩
  · intro t b
    by_cases e : t<trial i
    · rw [after,splice,if_pos e,g _ e]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
    rw [d]
    by_cases c : trial i+u=endTime (q+i)-1
    · rw [c,z.2]
      exact Column.contact (a.run u) (by unfold flightTime steps;unfold trial endTime at c;omega)
    rw [Column.incoming (a.run u) (by unfold flightTime steps;unfold trial endTime at b c;omega),
      Column.idle,clock]
    exact same (by unfold Column.offset site steps trial;omega)
  obtain ⟨u,f⟩ := Nat.exists_eq_add_of_le (show trial i≤endTime (q+i) by unfold trial endTime;omega)
  rw [f,d]
  exact Column.contact (a.run u) (by unfold flightTime steps;unfold trial endTime at f;omega)

theorem Sent.advance (s : Sent x p) (l : q+i<p) :
    First (double (after x q i)) (endTime (q+i)) :=
  (force (s.before l) (fun _ b => s.arrives.1 _ (by unfold trial endTime at *;omega))).first

theorem endless (q i : Nat) :
    pointValue bare q i=false ∧ Quiet (trace bare 2) ∧
    First (double (after bare q i)) (endTime (q+i)) :=
  ⟨pin (blank q i),Mill.Socket.neutral,
    (force (blank q i) fun t _ => Mill.Socket.neutral t).first⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Meet
