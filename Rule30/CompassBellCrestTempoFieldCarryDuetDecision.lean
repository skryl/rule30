import Rule30.CompassBellCrestTempoFieldCarryDuetDiagnostic

/-! Two continuous detectors recognize the same nonregular marked tag language.
One reports each differing digit. The other reports actual starts of marks in
the converted Chime program, including later generated commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Echo (Pattern)


def rings (x : Row) := ∃t,alarm (run x) t
def sounds (x : Row) := ∃t,Ping.test (run x) 1 t

theorem ringsIff (u v : Menu) : rings (install u v) ↔ u≠v := by
  simp only [rings,stream]
  constructor
  · rintro ⟨_,i,_,d⟩ h
    exact d (congrFun h _)
  intro h
  obtain ⟨i,p⟩ := least h
  exact ⟨_,i,rfl,p.2⟩

theorem soundsIff (u v : Menu) : sounds (install u v) ↔ u≠v := by
  simp only [sounds,ping]
  constructor
  · rintro ⟨_,k,_,d,_⟩
    exact (rawIff _ _).mp ⟨k,d⟩
  intro h
  obtain ⟨i,p⟩ := least h
  have g := (firstPing p).1
  exact ⟨_,(ping _ _ _).mp g⟩

theorem correct (w : Word) :
    SparseTag.Reaches (CTS.initial SparseTag.program w) ↔ rings (row w) :=
  (meaning w).trans (ringsIff _ _).symm

theorem actual (w : Word) :
    SparseTag.Reaches (CTS.initial SparseTag.program w) ↔ sounds (row w) :=
  (meaning w).trans (soundsIff _ _).symm

theorem converted (w : Word) : Halts CTS.next Chime.target.marked (entry w) ↔ sounds (row w) :=
  (source w).symm.trans (actual w)

theorem nonregular :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular (fun w => sounds (row w)) :=
  SparseTag.nonregular (fun _ _ => (actual _).symm)

theorem digitsNonregular :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular (fun w => rings (row w)) :=
  SparseTag.nonregular (fun _ _ => (correct _).symm)

theorem byWhen (w : Word) (h : SparseTag.Reaches (CTS.initial SparseTag.program w)) :
    ∃i,i<4*w.length+1 ∧ start (west (data w)) (east (data w)) i ∧
      alarm (run (row w)) (stamp i) ∧
      (∀s<stamp i,¬alarm (run (row w)) s) ∧
      Ping.test (run (row w)) 1 (pulse (turnAt (west (data w)) i)) ∧
      (∀s<pulse (turnAt (west (data w)) i),¬Ping.test (run (row w)) 1 s) ∧
      Chime.target.marked
        (Chime.go (entry w) (Chime.date (tape (data w)) (turnAt (west (data w)) i)+1)) := by
  obtain ⟨i,d⟩ := least ((meaning w).mp h)
  have a := (first _ _ _).mpr ⟨_,rfl,d⟩
  have b := firstPing d
  exact ⟨_,Nat.lt_of_lt_of_le (below _ d.2) (size w),d,a.1,a.2,b.1,b.2,
    (visits w _).2.2.2.2.mpr (firstJoint d).1⟩

theorem live (w : Word) (k : Nat) :
    Contacts (run (row w) (period*k+8614)) (-8614)
      (Chime.current (tape (data w)) k) (Chime.menu (tape (data w)) k) := by
  rw [loaded]
  obtain ⟨p,q⟩ := Choral.loaded (tape (data w))
  have f := (p.facts k).1
  rwa [q] at f

theorem afterLast (w : Word) (k : Nat) (l : 6*(data w).length≤k) :
    Chime.menu (tape (data w)) k=decide (k%3=0) := by
  rw [Chime.tailMenu _ _ (by rw [length];exact l),Chime.tick,length,
    show (k-6*(data w).length)%3=k%3 by omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
