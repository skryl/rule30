import Rule30.CompassQueueFlareDriftGridRoute

/-! Exact all-tick stationary receiver with a fixed 858-tick stride and an unbounded number of literal input sites. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

theorem drive.wave (h : drive x n) (t : Nat) :
    Wave (run x (33+t)) (site (44+33*n)) t := by
  have a : Wave (run x 33) (origin n) 0 := by
    have e := h.pulse
    rw [Wave,show center (origin n) 0=origin n by simp [center]]
    refine ⟨e.1,?_⟩
    rw [←Port.shrink _ _ 10 5 (by decide),e.2]
    decide
  have b := a.run t
  rw [←run_add,Nat.zero_add,show origin n=site (44+33*n) by unfold origin shift site;omega] at b
  exact b

theorem drive.first (h : drive x n) : Hit (trace x 2) (date n) := by
  have z : clock (date n)=true ∧ clock (date n-1)=false := by
    rw [clock,clock,same (i:=40+39*↑(date n)) (j:=40+39*50) (by unfold date;omega),
      same (i:=40+39*↑(date n-1:Nat)) (j:=40+39*49) (by unfold date;omega)]
    decide
  refine ⟨?_,?_,z.1,by unfold date;omega,z.2⟩
  · intro t b
    by_cases e : t<33
    · have a := Meet.Sent.unchanged h (t:=t) (j:=2-shift n) (by unfold Meet.pos shift;omega)
      rw [slideRun,slide,Int.sub_add_cancel,Mill.Socket.orbit] at a
      rw [trace,a,clock]
      exact same (by unfold shift;omega)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
    rw [trace]
    by_cases c : 33+u=date n-1
    · rw [show clock (33+u)=false by rw [c];exact z.2]
      exact Column.contact (h.wave u) (by unfold flightTime;unfold date at c;omega)
    rw [Column.incoming (h.wave u) (by unfold flightTime;unfold date at b c;omega),
      Column.idle,clock]
    exact same (by unfold Column.offset site;omega)
  rw [trace,show date n=33+(1161+858*n) by unfold date;omega]
  exact Column.contact (h.wave _) (by unfold flightTime;omega)

theorem drive.report (h : drive x n) : First (double (trace x 2)) (date n) := h.first.first

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
