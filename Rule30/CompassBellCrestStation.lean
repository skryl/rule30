import Rule30.CompassBellCrestStationState
import Rule30.CompassBellCrestStationDiagnostic

/-!
The fixed 01 alarm reports the unique generated mark on the two
specified inputs. Its first report is 3344 ticks after that opening.
The causal tests use separate trajectories with a single cell changed
at the opening. No interventions enter the detection theorem.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
open Watched.Control (First)
open Queue.Tower (trial)
open Queue.Tower.Sentry (flip)

theorem report (b : Bool) (t : Nat) :
    First (line b) t ↔
    ∃ j, (look (line b) (beat j)).signal=true ∧ t=beat j+3344 := by
  constructor
  · intro h
    cases b
    · exact False.elim (silent ⟨_,h.1⟩)
    have e : t=3740 := by
      rcases Nat.lt_trichotomy t 3740 with d|d|d
      · exact False.elim (first.2 _ d h.1)
      · exact d
      exact False.elim (h.2 _ d first.1)
    exact ⟨1,(simulation true 1).2,e⟩
  rintro ⟨j,g,rfl⟩
  rw [(simulation b j).2,Bool.and_eq_true,decide_eq_true_eq] at g
  rw [g.1,g.2]
  exact first

theorem aperture (b : Bool) :
    run (line b) 396 444=(!b) ∧ run (line b) 396 450=true ∧
    run (line b) 396 458=true := by
  have h := reading b 396
  have v : record (start b+396)=⟨!b,true,true,true,true⟩ :=
    by cases b <;> decide +kernel
  rw [v] at h
  have l := congrArg Scope.low h
  have f := congrArg Scope.flag h
  have a := congrArg Scope.head h
  dsimp only [look] at l f a
  rw [show (52+ -4+↑(396:Nat):Int)=444 by decide] at l
  rw [show (52+2+↑(396:Nat):Int)=450 by decide] at f
  rw [show (52+10+↑(396:Nat):Int)=458 by decide] at a
  exact ⟨l,f,a⟩

theorem natural (b : Bool) :
    Watched.alarm.eventually (run (line b) 396) ↔ b=true := by
  cases b
  · refine iff_of_false ?_ (by decide)
    rintro ⟨n,h⟩
    exact silent ⟨396+n,by rw [run_add];exact h⟩
  refine iff_of_true ⟨3344,?_⟩ rfl
  rw [←run_add]
  exact first.1

theorem lowerWire (b a : Bool) :
    Watched.alarm.eventually (trial (run (line b) 396) 444 a) ↔ a=false := by
  by_cases e : a=(!b)
  · rw [←(aperture b).1] at e
    rw [e,Queue.Tower.identity,natural,(aperture b).1]
    cases b <;> decide
  rw [show a=(!(run (line b) 396 444)) by rw [(aperture b).1];cases b <;> cases a <;> simp_all]
  change Watched.alarm.eventually (changed b 444) ↔ _
  rw [(aperture b).1]
  cases b
  · exact iff_of_true ⟨_,induces.1⟩ rfl
  exact iff_of_false suppressesLower (by decide)

theorem upperWire (i : Int) (h : i=450 ∨ i=458) (a : Bool) :
    Watched.alarm.eventually (trial (run (line true) 396) i a) ↔ a=true := by
  have e : run (line true) 396 i=true := by
    rcases h with rfl|rfl
    · exact (aperture true).2.1
    exact (aperture true).2.2
  cases a
  · rw [show false=(!(run (line true) 396 i)) by rw [e];rfl]
    change Watched.alarm.eventually (changed true i) ↔ _
    rw [e]
    apply iff_of_false _ (by decide)
    rcases h with rfl|rfl
    · exact suppressesMark
    exact suppressesHead
  have f := (natural true).mpr rfl
  have q := Queue.Tower.identity (run (line true) 396) i
  rw [e] at q
  exact iff_of_true (by rw [q];exact f) rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
