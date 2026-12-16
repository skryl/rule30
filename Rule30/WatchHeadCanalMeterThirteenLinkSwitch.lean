import Rule30.WatchHeadCanalMeterThirteenLinkClock

import Rule30.WatchHeadCanalMeterThirteenLinkRoute

/-! The external intervention changes only one cell. Its new
arrival time and the preceding active lap are forced by Rule 30. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
open Cycle (date)
variable {x : Row} {y : Nat → Row} {j n : Nat} {b : Bool}

theorem action (q : ∀i<date j,Lower (y i) 0 (11+i) ∧ ¬hit (y i) 0)
    (d : ∀k<j,y (date k) 2=false) (c : Contact (y (date j)) b)
    (f : ∀k,y (date j+k)=run (y (date j)) k) :
    Report y (j+hold b) := by
  have e : date (j+hold b)=date j+13*hold b := by unfold date;omega
  have m : date (j+hold b)+5=date j+wait b := by
    cases b <;> unfold hold wait at * <;> simp at * <;> omega
  apply report
  · intro i l
    by_cases a : i<date j
    · exact q i a
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
    rw [f]
    obtain ⟨r,h⟩ := c.before (t:=k) (by omega)
    exact ⟨r.phase (by unfold date;omega),h⟩
  · refine ⟨?_,?_⟩
    · change y (date (j+hold b)) 2=true
      rw [e,f]
      exact c.up
    intro i l v
    by_cases a : i<j
    · exact Bool.false_ne_true ((d i a).symm.trans v)
    have g : b=false := by cases b <;> first | rfl | (change i<j+0 at l;omega)
    rw [g] at l
    change i<j+1 at l
    rw [show i=j by omega,c.bit,g] at v
    contradiction
  · rw [m,f];exact c.arrival
  intro k
  rw [m,Nat.add_assoc,f,f,run_add]

theorem sent (h : Start x (bearing n) (true,true)) :
    Report (run x) (lap n) := by
  obtain ⟨a,f⟩ := routed h
  exact action (fun i l => ⟨a.1 i (by omega),f i l⟩) a.2.1 a.2.2 (run_add _ _)

theorem select (h : Start x (bearing n) (true,true)) (v : Bool) :
    Report (toggle (run x) (lap n) v) (lap n+hold v) := by
  obtain ⟨a,f⟩ := routed h
  apply action
  · intro i l
    rw [toggle,Cycle.applyAt,splice.left l]
    exact ⟨a.1 i (by omega),f i l⟩
  · intro k l
    rw [toggle,Cycle.applyAt,splice.left (by unfold date;omega)]
    exact a.2.1 k l
  · rw [toggle,Cycle.applyAt,splice.same]
    exact a.2.2.set v
  exact fun _ => splice.after _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
