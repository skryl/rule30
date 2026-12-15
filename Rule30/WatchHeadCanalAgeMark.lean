import Rule30.WatchHeadCanalAgeRun

/-! In particular a physically marked generated head cannot share
its natural launch tick with a negative command boundary for the
same table and period. This does not constrain later alarms. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age
open Compass.Pulse (Word)
open Fast (Clock)

variable {p : Plan.Target} {c f : Clock} {w x : Word} {k l u t : Nat}

theorem generatedMark (h : Run p.prog c 0 k u) (g : Run p.prog f 0 l t)
    (a : c.E=launch 0 w) (b : f.E=launch 0 x)
    (q : c.P=f.P) (r : c.P*u=f.P*t) (s : w.length≤k)
    (m : c.Mark p.prog.size p.mark.val (c.row u)) :
    k=l ∧ w=x ∧ f.Mark p.prog.size p.mark.val (f.row t) := by
  have e := (c.mark (p:=p) (h.endState (c.start a))).mpr m
  have v : current p.prog w k≠[] := by
    have z := e.2
    intro y
    rw [current] at y
    rw [y] at z
    contradiction
  obtain ⟨rfl,rfl⟩ := generatedOnly h g a b q r s v
  exact ⟨rfl,rfl,(f.mark (p:=p) (g.endState (f.start b))).mp e⟩

theorem fixedCandidate (h : Run p.prog c 0 k u) (g : Run p.prog f 0 l t)
    (a : c.E=launch 0 w) (b : f.E=launch 0 x)
    (q : c.P=f.P) (r : c.P*u=f.P*t)
    (m : c.Mark p.prog.size p.mark.val (c.row u))
    (z : ¬f.Mark p.prog.size p.mark.val (f.row t)) :
    k=l ∧ w.take k=x.take k ∧ k<w.length ∧ (w.drop k).head?=some true := by
  have e := (c.mark (p:=p) (h.endState (c.start a))).mpr m
  have v : k<w.length := Nat.lt_of_not_ge fun s =>
    z (generatedMark h g a b q r s m).2.2
  obtain ⟨y,o⟩ := simultaneous h g a b q r
  refine ⟨y,o,v,?_⟩
  have d : (current p.prog w k).head?=some true := e.2
  rw [reading _ _ (Nat.le_of_lt v)] at d
  cases u : w.drop k
  · have := List.drop_eq_nil_iff.mp u
    omega
  rw [u] at d
  exact d

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age
