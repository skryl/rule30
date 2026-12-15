import Rule30.DoubleTapeRemoteRead

/-! Read a guarded terminal bit with a fixed spatial word. On a
positive instance the first hit is at a known date. On a negative
instance no hit is possible at any time. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open Two.Feedback.Five

def First (x : Row) (t : Nat) :=
  alarm.fires (run x t) ∧ ∀ u<t,¬alarm.fires (run x u)

variable {x : Row} {T m t : Nat} {q : Bool}

theorem Terminal.sound (h : Terminal x T q) (large : index T≤m)
    (f : alarm.fires (run (shift x (site m)) t)) : date T m≤t ∧ q=false := by
  rw [translated,fires] at f
  by_cases l : t<T+78
  · exact False.elim (h.early large l f)
  have a := h.lane
  let u := t-(T+78)
  have b : T+78+u=t := by unfold u;omega
  have w := late x T m u
  rw [b] at w
  have z := w.mp f
  cases q
  · refine ⟨?_,rfl⟩
    apply Classical.byContradiction
    intro n
    unfold date at n
    exact west_absent a (by omega) z
  exact False.elim (far a (by unfold index at large;omega) u z)

theorem Terminal.hit (h : Terminal x T false) (m : Nat) :
    alarm.fires (run (shift x (site m)) (date T m)) := by
  rw [translated,fires,date,late]
  exact west_match h.lane _

theorem Terminal.first (h : Terminal x T q) (large : index T≤m) (t : Nat) :
    First (shift x (site m)) t ↔ t=date T m ∧ q=false := by
  constructor
  · rintro ⟨w,b⟩
    obtain ⟨l,f⟩ := h.sound large w
    subst q
    exact ⟨Classical.byContradiction fun n => b _ (by omega) (h.hit _),rfl⟩
  rintro ⟨rfl,rfl⟩
  refine ⟨h.hit _,?_⟩
  intro u lt f
  exact Nat.not_le.mpr lt (h.sound large f).1

theorem Terminal.eventually (h : Terminal x T q) (large : index T≤m) :
    alarm.eventually (shift x (site m)) ↔ q=false := by
  refine ⟨fun ⟨_,f⟩ => (h.sound large f).2,?_⟩
  rintro rfl
  exact ⟨_,h.hit _⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
