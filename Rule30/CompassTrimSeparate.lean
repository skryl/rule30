import Rule30.CompassTrimLevels

/-!
A fixed three-rule example with a nonregular mark language.
The first marked generation is exactly one greater than the
lower left level, giving a logarithmic lower bound.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trim

open Triad
open CTS (initial next)

def left (n : Nat) := input (level 0 n)
def right (n : Nat) := input (level 1 n)
def fires (w : List Bool) := Halts next exampleTable.marked (initial exampleTable.prog w)
def event (w : List Bool) (k : Nat) :=
  exampleTable.reports (iterateSource exampleTable.advance (exampleTable.start w) k)

theorem combined (n m : Nat) :
    view exampleTable rfl (exampleTable.start (left n++right m))=(0,pair n m) := by
  have y : left n++right m=input (pair n m) := by
    simp only [left,right,input,pair,List.flatMap_append]
  rw [y,install]

theorem sizes (n m : Nat) :
    (left n++right m).length=3*(4^n+4^m) := by
  rw [List.length_append,left,right,(liftFacts _).2.1,(liftFacts _).2.1,
    sizeLevel,sizeLevel,Nat.mul_add]

theorem run (n m i : Nat) :
    event (left n++right m) i ↔
      marked (iterateSource (Triad.step exampleCode) (0,pair n m) i) := by
  rw [event,hits exampleTable rfl,combined]
  rfl

theorem first {n m : Nat} (v : n<m) :
    event (left n++right m) (n+1) ∧ ∀ i≤n, ¬event (left n++right m) i := by
  have h := alarm v
  constructor
  · rw [run]
    have a := h.before (Nat.le_refl _)
    rw [Nat.sub_self,First] at a
    exact a
  intro i hi
  rw [run]
  have a := h.before (by omega : i≤n+1)
  rw [show n+1-i=(n-i)+1 by omega,First] at a
  exact a.1

theorem markedIff (w : List Bool) : fires w ↔ ∃ k, event w k := by
  rw [fires,←exampleTable.source_start,exampleTable.reach_iff]
  rfl

theorem unequal {n m : Nat} (v : n<m) : fires (left n++right m) :=
  (markedIff _).mpr ⟨n+1,(first v).1⟩

theorem equal (n : Nat) : ¬fires (left n++right n) := by
  rw [markedIff]
  rintro ⟨k,h⟩
  rw [run] at h
  obtain ⟨i,f⟩ := earliest h
  exact tied n i f

theorem nonregular {S : Type} (start : S) (read : S → Bool → S) (done : S → Bool)
    (ok : ∀ w : List Bool, done (w.foldl read start)=true ↔ fires w) :
    ∃ f : Nat → S, ∀ i j, f i=f j → i=j := by
  let f := fun n => (left n).foldl read start
  have apart (i j : Nat) (v : i<j) (e : f i=f j) : False := by
    have g := (ok _).mpr (unequal v)
    rw [List.foldl_append] at g
    apply equal j
    apply (ok _).mp
    rw [List.foldl_append]
    exact (congrArg (fun s => done ((right j).foldl read s)) e).symm.trans g
  refine ⟨f,fun i j e => ?_⟩
  rcases Nat.lt_trichotomy i j with v|v|v
  · exact False.elim (apart _ _ v e)
  · exact v
  exact False.elim (apart _ _ v e.symm)

theorem noAutomaton (k : Nat) (start : Fin k)
    (read : Fin k → Bool → Fin k) (done : Fin k → Bool)
    (ok : ∀ w : List Bool, done (w.foldl read start)=true ↔ fires w) : False := by
  obtain ⟨f,g⟩ := nonregular start read done ok
  have t := numbers (fun i => (f i).val) (k+1) k (fun i _ => (f i).isLt)
    (fun i j _ _ h => g i j (Fin.ext h))
  omega

end Rule30.Rotor.Front.Pair.Compass.Trim
