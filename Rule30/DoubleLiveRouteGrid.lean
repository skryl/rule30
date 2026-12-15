import Rule30.DoubleLiveRouteGridRun

/-!
Any finite two-counter program up to any given instruction horizon,
on a single Rule 30 orbit. The local return rule reads only the
current packet and keeps no observer state. Its finite lag table
depends on the chosen horizon. Unselected halt packets may also
emit, so the detector is sampled at the returns.
-/
namespace Rule30.Two.Grid
open Ray (Label Table State)
open Double.Live

variable {m h t x y : Nat} {p : Table m} {s : State m} {z : Row}

def input (x y : Nat) := List.replicate x true ++ List.replicate y false
def load (p : Table m) (h : Nat) (v : List Bool) := board p h (v.count true) (v.count false) 0
def encoder (p : Table m) (h : Nat) := encoding (load p h)
def installed (p : Table m) (h : Nat) (s : State m) := (encoder p h).row (input s.x s.y)
def view (p : Table m) (h : Nat) (s : State m) (t : Nat) :=
  visit h s.pc (installed p h s) t

theorem prepare (p : Table m) (h : Nat) (s : State m) :
    Ready p h s.x s.y (installed p h s) := by
  have g : load p h (input s.x s.y)=board p h s.x s.y 0 := by
    simp [load,input,List.count_replicate]
  rw [installed,encoder,encoded,g]
  exact fits_seed _ _ _

theorem reached (p : Table m) (h : Nat) (s : State m) (l : t≤h) :
    Position p h s.x s.y t (iterateSource (step p) s t) (view p h s t) :=
  (prepare p h s).run l

theorem report (p : Table m) (h : Nat) (s : State m) (l : t≤h) :
    let v := view p h s t
    let r := iterateSource (step p) s t
    pc m v=r.pc.val ∧ v (-59)=decide (0<r.x) ∧ v (-123)=decide (r.y=0) ∧
      choice m v=exit p r ∧
      (Halve.alarm.fires (run v 187) ↔ stopped p r) := by
  have g := (reached p h s l).packet l
  refine ⟨g.pc,g.tests.1,?_,g.choice,g.halt⟩
  rw [g.tests.2]
  cases (iterateSource (step p) s t).y <;> simp

theorem times (p : Table m) (h : Nat) (s : State m) (l : t≤h) :
    ∃ n, view p h s t=run (installed p h s) n ∧
      (t<h → radius m≤lag m h (view p h s t) ∧
        view p h s (t+1)=run (installed p h s) (n+lag m h (view p h s t))) :=
  (prepare p h s).times l

def sampled (p : Table m) (h : Nat) (s : State m) :=
  ∃ t, t≤h ∧ Halve.alarm.fires (run (view p h s t) 187)

theorem bounded (p : Table m) (h : Nat) (s : State m) :
    sampled p h s ↔ ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  apply exists_congr
  intro t
  by_cases l : t≤h
  · rw [(report p h s l).2.2.2.2]
  simp [l]

/-- The quantifier ranges over finite installations, one per
horizon. It does not produce a single unbounded simulation. -/
theorem family (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔ ∃ h, sampled p h s := by
  constructor
  · rintro ⟨k,e⟩
    exact ⟨k,(bounded _ _ _).mpr ⟨k,Nat.le_refl _,e⟩⟩
  rintro ⟨h,g⟩
  obtain ⟨t,_,e⟩ := (bounded _ _ _).mp g
  exact ⟨t,e⟩

/-- Direct link to the single-number arithmetic target. The same
physical samples cover exactly the first h+1 remainder lookups. -/
theorem residue (p : Table m) (h : Nat) (s : State m) (l : t≤h) :
    let n := iterateSource (Residue.compile p).next (Residue.encode s) t
    let v := view p h s t
    pc m v=(Residue.read m n).val ∧
      (Halve.alarm.fires (run v 187) ↔ (Residue.compile p).done n) := by
  dsimp only
  rw [Residue.trajectory,Residue.test]
  refine ⟨?_,(report p h s l).2.2.2.2⟩
  rw [Residue.encode,(Residue.fields _ _).1,(report p h s l).1]

end Rule30.Two.Grid
