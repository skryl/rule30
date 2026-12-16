import Rule30.WatchHeadCanalTow

/-! The port launches one genuine westward packet precisely on
two lows. The same stationary detector runs on every branch.
Theorem route applies at any time the port reaches its ready row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
open Quick.Seven.Library

def lead (x : Row) (t : Nat) :=
  Steer.alarm.fires (run x t) ∧ ∀u<t,¬Steer.alarm.fires (run x u)

def sent (x : Row) (n : Nat) (a b : Bool) :=
  if a || b then ¬Steer.alarm.eventually x else lead x (155+65*n)

variable {n : Nat} {x : Row} {a b : Bool}

theorem Ready.contacts {j : Int} (h : Ready x j a b) : x (j+2)=a ∧ x j=b := by
  have p := h.east 2 (by decide)
  have q := h.east 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at q
  exact ⟨p.symm.trans (by cases a <;> cases b <;> decide +kernel),
    q.symm.trans (by cases a <;> cases b <;> decide +kernel)⟩

theorem route (h : Ready x (19*↑n+44) a b) (l : 8≤n) : sent x n a b := by
  have f : ∀u<lag a b, ¬Steer.alarm.fires (run x u) := by
    intro u hu
    have r : lag a b≤155 := by unfold lag;split;decide;split <;> decide
    apply Steer.blank (s:=19*↑n+44+54+25*↑u)
    intro i hi
    rw [←Steer.run_wall]
    exact light_cone (fun k _ _ => h.lower k (by omega))
  have p := h.launch
  rw [sent]
  split
  · rename_i e
    rw [e] at p
    have g : -44≤shift a b := by unfold shift;split;decide;split <;> decide
    rintro ⟨t,q⟩
    by_cases lt : t<lag a b
    · exact f t lt q
    rw [show t=lag a b+(t-lag a b) by omega,run_add] at q
    exact Steer.never p (by omega) _ q
  rename_i e
  have ab : a=false ∧ b=false := by cases a <;> cases b <;> simp_all only [Bool.or_false,
    Bool.or_true,Bool.true_or,not_true_eq_false,Bool.false_eq_true,not_false_eq_true,and_self]
  obtain ⟨rfl,rfl⟩ := ab
  change Steer.Present (run x 155) (19*↑n+44+ -44) false at p
  rw [show 19*↑n+44+ -44=19*(↑n:Int) by omega] at p
  obtain ⟨g,w⟩ := Steer.arrival p
  refine ⟨by rw [run_add];exact g,?_⟩
  intro t lt
  by_cases q : t<155
  · exact f t q
  rw [show t=155+(t-155) by omega,run_add]
  exact w _ (by omega)

theorem route_iff (h : Ready x (19*↑n+44) a b) (l : 8≤n) :
    Steer.alarm.eventually x ↔ x (19*↑n+44+2)=false ∧ x (19*↑n+44)=false := by
  have s := route h l
  rw [h.contacts.1,h.contacts.2]
  cases a <;> cases b
  · exact iff_of_true ⟨_,(show lead x (155+65*n) from s).1⟩ ⟨rfl,rfl⟩
  all_goals exact iff_of_false s (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
