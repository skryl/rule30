import Rule30.SuccinctWestCubeCounterTripleLaunch

/-! A single stationary detector reports either a failed product
or, a tick later, the failure of the third input to be low. The one
excluded assignment remains silent at all times. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six.Triple
set_option Elab.async false
set_option maxHeartbeats 4500000
attribute [local irreducible] Rule30.run

variable {x : Row} {k : Nat} {up q c : Bool}

theorem arrive (h : Ready x (left k) up q c) :
    Ready (run x (140509184*k)) (-90957) up q c := by
  have a := cruise h k
  rw [show left k+↑(140509184*k:Nat)= -90957 by unfold left date;omega] at a
  exact a

theorem quiet (h : Ready x (left k) up q c) (t : Nat) (l : t<date k) :
    ¬Dock.alarm.fires (run x t) := by
  by_cases a : t<140509184*k
  · apply Dock.prior (3+↑(25:Nat)-(left k+↑(35:Nat)))
    exact fun _ c => Transport.east h _ (by unfold left date;omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [run_add]
  exact approach (arrive h) j (by unfold date at l;omega)

theorem report (h : Ready x (left k) up q c) :
    (Dock.alarm.fires (run x (date k)) ↔ (up && q)=false) ∧
      run x (date k+1) 0=(c ^^ (up && q)) := by
  rw [date,Nat.add_assoc,run_add,run_add]
  exact ⟨read (arrive h),write (arrive h)⟩

theorem first (h : Ready x (left k) up q c) (b : (up && q)=false) :
    Dock.alarm.fires (run x (date k)) ∧ ∀t,t<date k → ¬Dock.alarm.fires (run x t) :=
  ⟨(report h).1.mpr b,quiet h⟩

theorem second (h : Ready x (left k) true true true) :
    Dock.alarm.fires (run x (date k+1)) ∧ ∀t,t<date k+1 → ¬Dock.alarm.fires (run x t) := by
  constructor
  · rw [date,Nat.add_assoc,run_add]
    exact (delayed (arrive h)).mpr rfl
  intro t l
  by_cases a : t=date k
  · rw [a,(report h).1]
    decide
  exact quiet h _ (by omega)

theorem pinned (k t : Nat) :
    run (board k true true false) (date k+t) 0=true ∧
    ¬Dock.alarm.fires (run (board k true true false) (date k+t)) := by
  rw [run_add]
  apply Dock.muted
  intro i l
  by_cases a : i< -1
  · exact lock k i a
  rw [date,run_add]
  have b := contact (arrive (start k true true false))
  rcases (show i= -1 ∨ i=0 by omega) with rfl|rfl
  · exact b.1
  exact b.2.1

theorem never (k t : Nat) : ¬Dock.alarm.fires (run (board k true true false) t) := by
  by_cases a : t<date k
  · exact quiet (start k true true false) t a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  exact (pinned k j).2

theorem alarm (k : Nat) (up q c : Bool) :
    Dock.alarm.eventually (board k up q c) ↔ (up && q && !c)=false := by
  by_cases a : (up && q)=false
  · rw [a,Bool.false_and]
    exact ⟨fun _ => rfl,fun _ => ⟨date k,(first (start k up q c) a).1⟩⟩
  have b : up=true ∧ q=true := by cases up <;> cases q <;> first | contradiction | decide
  rw [b.1,b.2]
  cases c
  · exact ⟨fun ⟨t,h⟩ => False.elim (never k t h),fun h => by contradiction⟩
  exact ⟨fun _ => rfl,fun _ => ⟨date k+1,(second (start k true true true)).1⟩⟩

end Rule30.Succinct.West.Wave.Cube.Counter.Six.Triple
