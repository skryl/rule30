import Rule30.TwinTruth

namespace Rule30.Twin
open RingScan RingScan.Carry

variable (p : Op) (t : Mask) (v : Bool)

theorem through (i : Nat) (hi : i≤10) :
    read p t v (20+i)=mid p.diff t.copy t.next (effective p t v) i := by
  induction i with
  | zero => exact bridge20 _ _ _
  | succ i ih =>
    rw [← Nat.add_assoc,read,ih (by omega),mid]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
    | _+10 => omega

theorem third :
    read p t v 30=ready (main p t v) :=
  (through p t v 10 (by decide)).trans (middle _ _ _ _).2.2

theorem closed (i : Nat) (hi : i≤12) :
    read p t v (30+i)=finish p.neg (main p t v) i := by
  induction i with
  | zero => exact third _ _ _
  | succ i ih =>
    rw [← Nat.add_assoc,read,ih (by omega),finish]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
    | _+12 => omega

theorem repeatable : read p t v 42=ready (result p t v) :=
  (closed p t v 12 (by decide)).trans (ending _ _)

theorem copies :
    (read p t v 20).x.bit=p.diff ∧
    (read p t v 21).x.bit=p.diff ∧
    (read p t v 27).y.bit=(!(p.diff || t.copy)) := by
  rw [bridge20,bridge,show 21=20+1 by rfl,through _ _ _ _ (by decide),
    show 27=20+7 by rfl,through _ _ _ _ (by decide)]
  exact ⟨rfl,(middle _ _ _ _).1,(middle _ _ _ _).2.1⟩

end Rule30.Twin
