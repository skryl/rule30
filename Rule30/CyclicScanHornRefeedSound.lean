import Rule30.CyclicScanHornRefeedWrite

/-! Both fixed detectors agree with the final selected run for all time. Every sensor bit is covered, including all windows crossing either or both interventions. -/
namespace Rule30.CyclicScan.Horn.Refeed
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

variable {x y : Row} {p q j t : Nat} {a b : Bool}

theorem Dock.sensors (g : Dock x p q j a) (v : Ready y p q a true)
    (l : 2≤j) (h : j<early p q) (r : quarter j≤t) :
    run x (t-quarter j) sensor=run y t sensor ∧
    (detector.fires (run x (t-quarter j)) ↔ detector.fires (run y t)) := by
  have d := (ordinary v l h).aligned
  rw [Seven.commonTrace g.aligned d,Seven.commonDetector g.aligned d,
    ←run_add,Nat.add_sub_of_le r]
  exact ⟨rfl,Iff.rfl⟩

theorem quietBefore (g : Ready x p q a true) (v : Ready y p q b true) (l : t<tick (late p q)) :
    run x t sensor=run y t sensor ∧ (detector.fires (run x t) ↔ detector.fires (run y t)) := by
  have e : ∀c : Bool,∀j,j<late p q → line p q c true j≠[] := by
    intro c j h
    exact before _ _ _ _ h
  constructor
  · apply g.identical v t
    intro j h
    have d : j<late p q := by unfold tick at l h;omega
    exact iff_of_false (e _ _ d) (e _ _ d)
  rw [(g.alarm t).2,(v.alarm t).2]
  have n : ∀c : Bool,¬signal p q c true t := by
    rintro c ⟨j,h,w⟩
    exact e c j (by unfold tick at l h;omega) w
  exact iff_of_false (n _) (n _)

theorem trace (g : Ready x p q a true) (v : Ready y p q b true) (u : Bool) (t : Nat) :
    path x p q u b t sensor=run y t sensor ∧
    (detector.fires (path x p q u b t) ↔ detector.fires (run y t)) := by
  have k := clock p q
  have d := interval p q
  by_cases h : t<quarter 2
  · rw [path,if_pos h]
    exact quietBefore g v (by omega)
  rw [path,if_neg h]
  split
  · have m := ready p q u true
    have z := (firstReady g u).sensors m (Nat.le_refl _) (by omega) (Nat.le_of_not_lt h)
    have w := quietBefore (t:=t) m v (by omega)
    exact ⟨z.1.trans w.1,z.2.trans w.2⟩
  exact (secondReady g u b).sensors v (by omega) d.2.1 (by omega)

def vertical (x : Row) (p q : Nat) (u v : Bool) (t : Nat) :=
  ∀d,d<4096 → path x p q u v (t+d) sensor=beat 0 d

theorem alarm (g : Ready x p q a true) (u v : Bool) (t : Nat) :
    (vertical x p q u v t ↔ signal p q v true t) ∧
    (detector.fires (path x p q u v t) ↔ signal p q v true t) := by
  have m := ready p q v true
  refine ⟨?_,(trace g m u t).2.trans (m.alarm t).2⟩
  rw [←(m.alarm t).1]
  unfold vertical found
  simp only [(fun s => (trace g m u s).1)]

end Rule30.CyclicScan.Horn.Refeed
