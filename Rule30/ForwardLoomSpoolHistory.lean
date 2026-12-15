import Rule30.ForwardLoomSpoolRead

/-! The current program advances at the unchanged Queue period.
Its first launch rank increases all holding times by the same
dyadic factor. The waits are selected from actual raw parses. -/
namespace Rule30.ForwardLoom.Spool
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock shape)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (live state reaches elapsed)
open Rotor.Front.Pair.Compass.Queue (launch formula)
open Spark.Source (program)

def elapsedAt (n : Nat) (w : Word) (k : Nat) := 2^(address n w)*elapsed program w k
def stamp (n : Nat) (w : Word) (k : Nat) := Fold.period n*elapsedAt n w k
def point (n : Nat) (w : Word) (k : Nat) :=
  Spark.tap (clock n w) (steps n w+k)+↑(stamp n w k)

namespace Past
variable {n i k : Nat} {w : Word}

theorem launchEq (_p : Past n w) (a : live program w k) :
    (clock n w).E+elapsedAt n w k=launch (3*(steps n w+k)) (state program w k).tape := by
  change launch (address n w) w+elapsedAt n w k=_
  rw [elapsedAt,show 3*(steps n w+k)=address n w+3*k by unfold address;omega,
    formula,formula,Nat.pow_add,Nat.mul_assoc,←Nat.mul_add]
  have e := (reaches a).2
  rw [formula,formula,Nat.pow_zero,Nat.one_mul] at e
  rw [e]

theorem bridge (p : Past n w) (a : live program w k) :
    delta n w+elapsedAt n w k=elapsed program (older n w) (steps n w+k) := by
  have g := (reaches (p.continueTo a)).2
  rw [p.later,←p.launchEq a] at g
  change _=launch (address n w) w+_ at g
  rw [←p.startAge,Nat.add_assoc] at g
  exact (Nat.add_left_cancel g).symm

theorem stateAt (p : Past n w) (a : live program w k) :
    (clock n w).State (state program w k) (elapsedAt n w k) := by
  have g := (reaches (p.continueTo a)).1
  rw [p.later] at g
  exact ⟨_,g,p.launchEq a⟩

theorem launched (p : Past n w) (a : live program w k) :
    let q := clock n w
    q.parse (q.row (elapsedAt n w k)) (3*(steps n w+k)) (state program w k).tape=true :=
  ((clock n w).parsed (p.launchEq a) ..).mpr ⟨rfl,rfl⟩

theorem movedRaw (p : Past n w) (x : Row) (t : Nat) :
    (clock n w).RawMove (shape program) x t ↔
      (Fold.clock n (older n w)).RawMove (shape program) x t := by
  constructor
  · rintro ⟨j,b,v,e,u⟩
    exact ⟨j,b,v,(p.identical ..).mp e,u⟩
  rintro ⟨j,b,v,e,u⟩
  exact ⟨j,b,v,(p.identical ..).mpr e,u⟩

theorem raw (p : Past n w) (a : live program w (k+1)) :
    let q := clock n w
    let t := elapsedAt n w k
    let s := state program w k
    q.State s t ∧ q.parse (q.row t) (3*(steps n w+k)) s.tape=true ∧
    ∃u,0<u ∧ (∀v,q.RawMove (shape program) (q.row t) v ↔ v=u) ∧
      t+u=elapsedAt n w (k+1) ∧ q.State (CTS.next s) (t+u) := by
  have d : live program w k := fun _ h => a _ (by omega)
  have h := p.continueTo a
  rw [←Nat.add_assoc] at h
  obtain ⟨_,_,u,b,g,e,_⟩ := Fold.raw n h
  rw [Nat.add_assoc,←p.bridge d,←p.bridge a,Nat.add_assoc] at e
  have z := Nat.add_left_cancel e
  refine ⟨p.stateAt d,p.launched d,u,b,?_,z,?_⟩
  · intro v
    rw [p.movedRaw,rowAt,p.bridge d]
    exact g v
  rw [z,←Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path.successor]
  exact p.stateAt a

theorem increasing (p : Past n w) (a : live program w k) (l : i<k) :
    stamp n w i<stamp n w k := by
  have b := Fold.increasing n (p.continueTo a) (Nat.add_lt_add_left l (steps n w))
  have d : live program w i := fun _ h => a _ (by omega)
  rw [Fold.stamp,Fold.stamp,←p.bridge d,←p.bridge a,Nat.mul_add,Nat.mul_add] at b
  exact Nat.lt_of_add_lt_add_left b

theorem history (p : Past n w) (a : live program w k) (l : k≤horizon n w) :
    run (code.row w) (stamp n w k) (point n w k)=true ↔ CTS.halted (state program w k) := by
  have g := (p.light (by have := p.bound;omega : steps n w+k≤Fold.index n)).physical (p.launchEq a)
  rw [pace] at g
  rw [p.installed,wrapped]
  exact (iff_of_eq (congrArg (·=true) g)).trans (Spark.vacant ..)

end Past
end Rule30.ForwardLoom.Spool
