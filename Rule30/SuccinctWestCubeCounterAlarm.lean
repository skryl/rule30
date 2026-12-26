import Rule30.SuccinctWestCubeCounterLaunch

/-! An alarm at a fixed physical site and a later register operation
on the same orbit. Both reports use the moving clock transition.
The all-time negative case is the rejected increment of three. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six.Receiver
open Rule30.Grid.Revisit.Majority.Higher.Lever.Sweep
set_option Elab.async false
set_option maxHeartbeats 5000000
attribute [local irreducible] Rule30.run

variable {x : Row} {k : Nat} {q : Bool} {b : Fin 4}

theorem arrive (h : Register x (left k) true q b) :
    Register (run x (548864*k)) (-30993) true q (add b (amount true q*k)) := by
  have v := motion h k
  rw [show left k+↑(548864*k:Nat)= -30993 by unfold left date;omega] at v
  exact v

theorem quiet (h : Register x (left k) true q b) (t : Nat) (l : t<date k) :
    ¬Dock.alarm.fires (run x t) := by
  by_cases a : t<548864*k
  · apply Dock.prior (3+↑(25:Nat)-(left k+↑(23:Nat)))
    exact fun _ c => Transport.east h.2 _ (by unfold left date;omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [run_add]
  exact approach (arrive h) j (by unfold date at l;omega)

theorem report (h : Register x (left k) true q b) :
    run x (date k) 0=(!q) ∧ (Dock.alarm.fires (run x (date k)) ↔ q=true) := by
  rw [date,run_add]
  exact read (arrive h)

theorem first (k : Nat) (b : Fin 4) :
    Dock.alarm.fires (run (board k true true b) (date k)) ∧
    ∀t,t<date k → ¬Dock.alarm.fires (run (board k true true b) t) :=
  ⟨(report (start k true true b)).2.mpr rfl,quiet (start k true true b)⟩

theorem pinned (k t : Nat) :
    run (board k true false 3) (date k+t) 0=true ∧
    ¬Dock.alarm.fires (run (board k true false 3) (date k+t)) := by
  rw [run_add]
  apply Dock.muted
  intro i l
  by_cases a : i< -6
  · exact lock k i a
  have w := arrive (start k true false 3)
  rw [show amount true false=0 by decide,Nat.zero_mul,show add 3 0=3 by decide] at w
  rw [date,run_add]
  exact band w _ (by omega) l

theorem never (k t : Nat) : ¬Dock.alarm.fires (run (board k true false 3) t) := by
  by_cases a : t<date k
  · exact quiet (start k true false 3) t a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  exact (pinned k j).2

theorem alarm (k : Nat) (q : Bool) : Dock.alarm.eventually (board k true q 3) ↔ q=true := by
  constructor
  · rintro ⟨t,h⟩
    cases q
    · exact False.elim (never k t h)
    rfl
  intro e
  rw [e]
  exact ⟨date k,(first k 3).1⟩

def event (x : Row) (k : Nat) := Patch.Break (run x (548864*k+30610)) (-381)

theorem handoff (h : Register x (left k) true q b) :
    ¬Patch.Break (run x (548864*k+30608)) (-379) ∧
    ¬Patch.Break (run x (548864*k+30609)) (-380) ∧
    (event x k ↔ q=true) ∧ run x (548864*k+30611) (-382)=q := by
  rw [event,run_add,run_add,run_add,run_add]
  have g := arrive h
  have a := beats g
  exact ⟨a.1,a.2.1,a.2.2.1,output g⟩

theorem linked (k : Nat) (q : Bool) :
    let x := board k true q 3
    (event x k ↔ Dock.alarm.eventually x) ∧
    Register (run x (548864*(k+1))) (left k+↑(548864*(k+1):Nat)) true q
      (add 3 (amount true (run x (548864*k+30611) (-382))*(k+1))) := by
  dsimp only
  have a := start k true q 3
  have z := (handoff a).2.2
  rw [alarm,z.2]
  exact ⟨z.1,motion a (k+1)⟩

end Rule30.Succinct.West.Wave.Cube.Counter.Six.Receiver
