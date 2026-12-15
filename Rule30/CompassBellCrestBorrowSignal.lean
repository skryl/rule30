import Rule30.CompassBellCrestBorrowTap

/-!
Clearing an actual generated source head at its point of use
removes the stationary report exactly when it is high and all
later operations propagate. This describes a separate run.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
open HiddenTile
open Register (detector)

def time (h : Nat) := Buffer.read (length h)

variable {a : Input} {i : Nat} {rs : List Buffer.Command}

theorem exact (a : Input) (t : Nat) :
    detector.fires (run (board a) t) ↔ t=time a.h ∧ a.hit := by
  have p := installed a
  rw [show length a.h=(plan a).length from (spanAll a).symm] at p
  rw [p.correct,spanAll,decision,decide_eq_true_eq]
  rfl

theorem eventually (a : Input) :
    detector.eventually (board a) ↔ Halts CTS.next target.marked (initial a.seed) := by
  rw [a.verdict]
  exact ⟨fun ⟨_,u⟩ => ((exact a _).mp u).2,fun p => ⟨_,(exact a _).mpr ⟨rfl,p⟩⟩⟩

theorem size (a : Input) :
    time a.h=351+62914*length a.h ∧
    (code.data a.seed).length=1669+260927*length a.h+2*a.seed.length+2 := by
  have z := And.intro (Buffer.bounds compile a.seed).1 (Buffer.tagSize compile a.seed)
  rw [parser,spanAll] at z
  exact z

def edited (a : Input) (i : Nat) (rs : List Buffer.Command) :=
  Buffer.intervention (board a) (headOps a i) rs

theorem pivotal (l : i<a.h) (q : plan a=headOps a i++Buffer.pass::rs) (t : Nat) :
    (detector.fires (run (board a) t) ∧ ¬detector.fires (edited a i rs t)) ↔
      t=time a.h ∧ (a.atStep (visit a i)).tape.head?=some true ∧
        ∀ b∈rs,b=Buffer.pass := by
  have p := installed a
  rw [show length a.h=(plan a).length from (spanAll a).symm,q] at p
  rw [edited,p.pivotal (by rfl),p.exposed.1,headValue,reads (Nat.le_of_lt l),time,
    ←show (plan a).length=length a.h from spanAll a,q]
  cases carry a i <;> simp [Buffer.pass]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
