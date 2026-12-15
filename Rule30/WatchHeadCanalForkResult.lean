import Rule30.WatchHeadCanalForkEffect

/-! Three distinct positive times and one permanent negative.
No phase, command, deadline or other input is supplied to the
physical detector. The raw observer is a separate specification. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
open Dock.Seed (prog goal source)

def visit (a b : Bool) := if b then 1 else if a then 3 else 0
def stamp (a b : Bool) := if b then 2*first a else if a then 7090 else 0
def arrival (n : Nat) (a b : Bool) :=
  (if b then if a then 1036192 else 1036049 else 1063869)+129*n

variable (n : Nat) (a b : Bool)

theorem occupied (h : a=true ∨ b=true) :
    let x := sender n a b
    let k := visit a b
    let d := stamp a b/2
    let s := source [a,b]
    Age.Run prog x 0 k d ∧
    (∀ i<k, ¬goal.marked (iterateSource CTS.next s i)) ∧
    goal.marked (iterateSource CTS.next s k) ∧
    x.Mark 2 1 (x.row d) ∧ x.row d (x.tap (3*k+1))=true ∧
    Watched.Control.First x.x (arrival n a b) := by
  cases b
  · have u : a=true := h.resolve_right (by decide)
    subst a
    exact ⟨(path n).1,(generated n).2.2.2.1,Dock.Seed.generation.2.2.2.2.2.1,
      (generated n).2.1,(generation n).2.2.2,late n⟩
  have p : Age.Run prog (sender n a true) 0 1 (first a) := by
    refine .step (.inr ⟨loaded n a true,(firstPass n a true).1.2.1⟩) ?_
    rw [Nat.zero_add]
    exact .ready _
  have e : stamp a true/2=first a := by cases a <;> decide
  dsimp only
  rw [e,show visit a true=1 from rfl]
  refine ⟨p,?_,?_,(firstState n a true).2.1.mpr rfl,(letters n a true).2.2,?_⟩
  · intro i l
    rw [show i=0 by omega]
    cases a <;> unfold Plan.Target.marked <;> decide +kernel
  · cases a <;> unfold Plan.Target.marked <;> decide +kernel
  cases a
  · exact early n
  exact both n

theorem works :
    let x := (code n).row [a,b]
    let c := sender n a b
    x=c.x ∧ c.Loaded prog ∧
    (Watched.alarm.eventually x ↔ Dock.Seed.marked [a,b]) ∧
    (Watched.alarm.eventually x ↔ ∃ i, c.RawReport (Fast.shape prog) 1 i 0) ∧
    (a=true ∨ b=true → Watched.Control.First x (arrival n a b)) ∧
    (a=false ∧ b=false → ∀ t, ¬Watched.alarm.fires (run x t)) := by
  have f (p : a=true ∨ b=true) : Watched.Control.First ((code n).row [a,b]) (arrival n a b) := by
    rw [installed]
    exact (occupied n a b p).2.2.2.2.2
  have g (p : a=false ∧ b=false) : ¬Watched.alarm.eventually ((code n).row [a,b]) := by
    rw [installed,p.1,p.2]
    exact empty n
  have e : Watched.alarm.eventually ((code n).row [a,b]) ↔ Dock.Seed.marked [a,b] := by
    rw [sourceTest]
    constructor
    · intro h
      by_cases m : a=true ∨ b=true
      · exact m
      exact False.elim (g (by cases a <;> cases b <;> simp_all) h)
    exact fun p => ⟨_,(f p).1⟩
  exact ⟨installed n a b,loaded n a b,e,e.trans (observed n a b),f,fun p t h => g p ⟨t,h⟩⟩

theorem launchTimes :
    stamp false true=6 ∧ stamp true true=770 ∧ stamp true false=7090 ∧
    arrival n false true<arrival n true true ∧ arrival n true true<arrival n true false := by
  refine ⟨rfl,rfl,rfl,?_⟩
  simp [arrival]

theorem firstMiss :
    let c := sender n true false
    ¬c.Mark 2 1 (c.row 385) ∧ c.row 385 (c.tap 4)=false ∧
    c.row 385 (c.tap 7)=true ∧ Tested c 4 770 6320 false ∧
    Tested c 7 770 6320 true ∧ Tested c 7 818 6272 true ∧
    MarkEdit c 10 3545 7090 ∧ ¬Watched.alarm.eventually (cut c 10 7090) :=
  ⟨fun h => Bool.false_ne_true ((firstState n true false).2.1.mp h),
    (generation n).1,(generation n).2.1,onMiss n,onBirth n,onRead n,(lateVeto n).2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
