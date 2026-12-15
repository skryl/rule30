import Rule30.TwoRayBlind

/-!
All phases of this compiler belong to one moving-frame orbit. An
unqualified test for an event anywhere in space and time cannot work
on this encoding, even with unrestricted access to the current row.
-/
namespace Rule30.Two.Ray.Boundary
open Ruler

def date (x : Nat) := Stored.boot parity (initial x)

theorem later (x y : Nat) (h : date x≤date y) (t : Nat) :
    frame (row x) (date y-date x+t)=frame (row y) t := by
  rw [row,row,Stored.prepare,Stored.prepare]
  change frame (bank (date x)) _=frame (bank (date y)) t
  rw [bank,bank,← add,← add,← Nat.add_assoc,Nat.add_sub_of_le h]

theorem arbitrarily_late (a : Nat) : ∃ x, a<date x ∧ accepts (initial x) := by
  let x := 2*(a+1)
  have h : x≤date x+1 := (Stored.init parity (initial x)).length true
  exact ⟨x,by unfold x at *;omega,even _⟩

/-- Any test that eventually succeeds on all halting inputs also
succeeds on every input, and succeeds arbitrarily late. -/
theorem contamination (test : Row → Prop)
    (complete : ∀ x, accepts (initial x) → ∃ t, test (frame (row x) t))
    (x limit : Nat) : ∃ t, limit<t ∧ test (frame (row x) t) := by
  obtain ⟨y,late,yes⟩ := arbitrarily_late (date x+limit)
  obtain ⟨t,ok⟩ := complete y yes
  refine ⟨date y-date x+t,by omega,?_⟩
  rwa [later x y (by omega)]

theorem no_frame_event :
    ¬∃ test : Row → Prop, ∀ x, (∃ t, test (frame (row x) t)) ↔ accepts (initial x) := by
  rintro ⟨test,h⟩
  obtain ⟨t,_,p⟩ := contamination test (fun x => (h x).2) 1 0
  exact odd 0 ((h 1).1 ⟨t,p⟩)

def anywhere (test : Row → Prop) (z : Row) := ∃ j : Int, test (fun i => z (j+i))

theorem translation (test : Row → Prop) (z : Row) (t : Nat) :
    anywhere test (frame z t) ↔ anywhere test (run z t) := by
  constructor
  · rintro ⟨j,h⟩
    refine ⟨j+t,?_⟩
    have e : (fun i => run z t (j+t+i))=(fun i => frame z t (j+i)) := by
      funext i
      rw [frame,show j+↑t+i=j+i+↑t by omega]
    rwa [e]
  rintro ⟨j,h⟩
  refine ⟨j-t,?_⟩
  have e : (fun i => frame z t (j-↑t+i))=(fun i => run z t (j+i)) := by
    funext i
    rw [frame,show j-↑t+i+↑t=j+i by omega]
  rwa [e]

theorem no_anywhere :
    ¬∃ test : Row → Prop, ∀ x, (∃ t, anywhere test (run (row x) t)) ↔ accepts (initial x) := by
  rintro ⟨test,h⟩
  apply no_frame_event
  refine ⟨anywhere test,fun x => ?_⟩
  simp only [translation,h]

end Rule30.Two.Ray.Boundary
