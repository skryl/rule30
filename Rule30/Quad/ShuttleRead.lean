import Rule30.Quad.ShuttleMux

/-!
All times in Read are relative to the row containing the selector
record, tick 1393. The two ports use different physical sites. The
first writable one transfers its data into the following record.
-/
namespace Rule30.Quad.Shuttle.Mux
open Radial (nor put)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def choice (y : Row) (a b c : Bool) : Prop :=
  if c then
    ¬Writable (run y 788) 0 far near 0 ∧
    Live (run y 1643) 0 near far 0 ∧
    run y 1643 30=b ∧
    run y 1644 29=(!b) ∧
    run y 1688 1=(!b) ∧
    run y 2270 43=(!b) ∧
    run y 2336 1=(!b) ∧
    Outcome (run y 1643) 0 near far 0 (!b)
  else
    Live (run y 788) 0 far near 0 ∧
    run y 788 58=a ∧
    run y 789 57=(!a) ∧
    run y 877 1=(!a) ∧
    run y 1179 15=(!a) ∧
    run y 1201 1=(!a) ∧
    Outcome (run y 788) 0 far near 0 (!a)

structure Read (y : Row) (a b c : Bool) : Prop where
  record : y 43=c
  retainedA : y 1404=a
  retainedB : y 1408=b
  restored : run y 66 1=c
  enables : run y 788 57=c
  selection : Selection y 0 far near 0 c
  read : choice y a b c

variable {y : Row} {a b : Bool}

private theorem chooseA (h : Live (run y 788) 0 far near 0) (e : run y 788 58=a) :
    choice y a b false := by
  have f : Outcome (run y 788) 0 far near 0 (!run y 788 58) := h.2.2.1
  rw [e] at f
  have s := f.stored
  rw [nextRecord,←run_add] at s
  have t := f.restored
  rw [←run_add] at t
  have u := f.held
  rw [←run_add] at u
  rw [choice,if_neg (by decide)]
  exact ⟨h,e,f.emitted,u,s,t,f⟩

private theorem chooseB (w : ¬Writable (run y 788) 0 far near 0)
    (h : Live (run y 1643) 0 near far 0) (e : run y 1643 30=b) :
    choice y a b true := by
  have f : Outcome (run y 1643) 0 near far 0 (!run y 1643 30) := h.2.2.1
  rw [e] at f
  have s := f.stored
  rw [nextRecord,←run_add] at s
  have t := f.restored
  rw [←run_add] at t
  have u := f.held
  rw [←run_add] at u
  rw [choice,if_pos rfl]
  exact ⟨w,h,e,f.emitted,u,s,t,f⟩

/-- The only diagnostic change is at the selector record, site 43. -/
theorem select (p q a b c : Bool) :
    Read (put (snapshot p q a b) 43 c) a b c := by
  have g := launch p q a b
  have s := g.archive.replay g.packed c
  obtain ⟨r,f,e,l,_⟩ := g.archive.select c
  have w : snapshot p q a b 1404=a := g.retainedA
  have v : snapshot p q a b 1408=b := g.retainedB
  refine ⟨by rw [put,if_pos rfl], by rw [put,if_neg (by decide),w],
    by rw [put,if_neg (by decide),v],f,e,l,?_⟩
  obtain ⟨_,_,_,_,_,_,_,a0,b0⟩ := check p q a b
  cases c with
  | false =>
    rw [Selection,if_neg (by decide)] at l
    exact chooseA l ((s 1).symm.trans a0)
  | true =>
    rw [Selection,if_pos rfl] at l
    have z := r.visit.1
    have t := z.commit.1.visited (z.completed s)
    rw [←run_add,←run_add] at t
    exact chooseB l.1 l.2 ((t 1).symm.trans b0)

/-- No change on the ordinary orbit. -/
theorem autonomous (p q a b : Bool) :
    Read (snapshot p q a b) a b (nor p q) := by
  have g := select p q a b (nor p q)
  have e : put (snapshot p q a b) 43 (nor p q)=snapshot p q a b := by
    funext i
    rw [put]
    split
    · subst i
      exact (launch p q a b).copied.symm
    rfl
  rwa [e] at g

end Rule30.Quad.Shuttle.Mux
