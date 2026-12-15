import Rule30.CompassGrowthCounterArmsPeriod

/-!
A label low at the end of the stable round is confirmed as stopped
by the next guard. A high label can never stop thereafter.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms.Start

variable {k : Nat} {p : Program k} {m : Money} {t : Nat} (s : Start p m t) (v : Bool)
include s

theorem through : t<count k m := by
  have a := s.initial
  rw [count,ends]
  omega

theorem stable_label :
    label (path p m t v (count k m))=label (path p m t v (limit k m)) := by
  have d := ends (k:=k) (m:=m)
  unfold count
  cases g : label (path p m t v (limit k m))
  · exact s.holds v (by omega) (by omega) g
  exact s.stays v g (by omega)

theorem endpoint :
    (path p m t v (count k m)).pc=none ↔ label (path p m t v (count k m))=false := by
  refine ⟨low _,?_⟩
  intro g
  rw [s.stable_label] at g
  have f := s.through
  have l : t≤limit k m := Nat.le_of_lt_succ f
  by_cases a : (path p m t v (limit k m)).pc=none
  · exact rests l (Nat.le_succ _) a
  have d := ((s.agrees v l).live a).1
  have r : slot k (limit k m)=slot k 0 := Arms.entry (bound k m+1)
  have e := ends (k:=k) (m:=m)
  have u : release p m (limit k m) false=true := (s.valid.released m _ _).mpr
    ⟨rfl,by rw [r];exact s.valid.guard,Nat.le_of_lt (s.valid.spent (by omega))⟩
  rw [count,path_step l,d,g,s.valid.progress,if_pos u]

theorem complete :
    Halts (Two.step (machine p)) (Two.stopped (machine p)) (candidate p m t v) ↔
      label (path p m t v (count k m))=false := by
  constructor
  · rintro ⟨i,h⟩
    have e : (path p m t v (t+i)).pc=none := by
      rw [path,Nat.add_sub_cancel_left]
      exact (stopped p _).mp h
    rw [s.stable_label]
    cases d : label (path p m t v (limit k m))
    · rfl
    have l := ends (k:=k) (m:=m)
    have a := low _ (rests (Nat.le_add_right _ _) (Nat.le_max_left (t+i) (limit k m)) e)
    rw [s.stays v d (by omega)] at a
    contradiction
  intro h
  exact ⟨count k m-t,(stopped p _).mpr ((s.endpoint v).mpr h)⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms.Start
