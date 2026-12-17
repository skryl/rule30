import Rule30.LampTwiceRun
import Rule30.LampTwiceBound

/-!
A fixed alarm on an autonomous growing word. Every hit from the
third round on has two earlier, decisive writes to one physical
cell. The first controls whether the second is tested. All four
settings use the ordinary evolution following the two assignments.
-/
namespace Rule30.Quick.LampTwice

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Keep the new value or put back the immediately preceding value
from the actual trajectory. -/
def value (u : Row) (t : Nat) (keep : Bool) :=
  if keep then run u t 5 else run u (t-1) 5

def setting (u : Row) (a b : Bool) :=
  experiment u (value u (choose u) a) (value u 15 b)

variable {u : Row} {x : Nat}

theorem Pair.table (p : Pair u) (a b : Bool) :
    Output (setting u a b) (a=true ∧ b=true) := by
  apply ((p.control _).table _).iff
  have s : value u (choose u) a=first u ↔ a=true := by
    cases a
    · exact iff_of_false p.firstChanged (by decide)
    exact iff_of_true rfl rfl
  have t : value u 15 b=second u ↔ b=true := by
    cases b
    · exact iff_of_false p.secondChanged (by decide)
    exact iff_of_true rfl rfl
  exact and_congr s t

/-- Both genuine writes recover the literal unedited row, including
all cells beyond the observed gate. -/
theorem actualRow (u : Row) : setting u true true=run u 15 := by
  change set (path u (first u) 15) (run u 15 5)=run u 15
  rw [normal,unchanged]

theorem Pair.decision (p : Pair u) :
    alarm.fires (run u 23) ∧ ¬Pace.clocked.fires (run u 25) ∧ Pace.clocked.fires (run u 33) := by
  have e := p.table true true
  rw [actualRow] at e
  have q := e.alarm.mpr ⟨rfl,rfl⟩
  have s : ¬Pace.clocked.fires (run (run u 15) 10) := fun a => e.early.mp a ⟨rfl,rfl⟩
  have f := e.delay ⟨rfl,rfl⟩
  rw [←run_add] at q s f
  exact ⟨q,s,f⟩

/-- Every low alarm after two full rounds has this cause. The
statement is in ordinary ticks and includes prior recovery passes. -/
theorem allHits (h : Ready x) (t : Nat) (l : 23≤t) :
    alarm.fires (run (row x) t) ↔
      ∃ j, t=8*j+23 ∧ Pair (run (row x) (8*j)) := by
  constructor
  · intro e
    obtain ⟨i,a,d⟩ := (h.reports t).mp e
    obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
    refine ⟨j,by omega,?_⟩
    rw [h.round]
    exact pair (h.stable _) d
  rintro ⟨j,rfl,p⟩
  rw [run_add]
  exact p.decision.1

theorem window (h : Ready x) (t : Nat) :
    ∃ r, t≤r ∧ r<t+1208 ∧ Pair (run (row x) r) ∧
      warning (run (row x) (r+15)) ∧ alarm.fires (run (row x) (r+23)) := by
  obtain ⟨i,l,b,d⟩ := LampNand.recurring false h ((t+7)/8+2)
  change i≤(t+7)/8+2+150 at b
  obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
  have p : Pair (run (row x) (8*j)) := by
    rw [h.round]
    exact pair (h.stable j) ((LampNand.zero_iff _).mp d)
  exact ⟨8*j,by omega,by omega,p,by rw [run_add];exact p.actual,
    by rw [run_add];exact p.decision.1⟩

/-- A finite input gives the same recurring control while its
eastern edge continues to move one site per ordinary tick. -/
theorem growing (w : List Bool) (n : Nat) :
    ∃ j, n≤j ∧ j≤n+150 ∧
      let u := run (code.row (w++[true])) (8*j)
      Pair u ∧ u (3+↑(w.length+8*j))=true ∧ ∀ i>w.length+8*j, u (3+↑i)=false := by
  have h := ready (w++[true])
  obtain ⟨i,l,b,d⟩ := LampNand.recurring false h (n+2)
  change i≤n+2+150 at b
  obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
  refine ⟨j,by omega,by omega,?_,high w j⟩
  rw [encoded,h.round]
  exact pair (h.stable _) ((LampNand.zero_iff _).mp d)

end Rule30.Quick.LampTwice
