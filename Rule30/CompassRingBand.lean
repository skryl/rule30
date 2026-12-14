import Rule30.CompassRingResidue

/-!
All clearance and restore comparisons below are on the actual
periodic-tail orbit. The reference stream is used only to prove the
values of those physical readings.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open HeadPilot (q live)
open Pulse (Word)

theorem advance (s t : Nat) : q.after (live s) t=live (s+t) :=
  HeadPilot.step s t

theorem lower (s : Nat) (i : Int) (h : i≤q.source) : live s i=q.stream s i := by
  rw [←HeadPilot.surrogate,HeadPilot.project,if_pos (by change i≤ -2 at h;omega)]

theorem left (j : Nat) : q.tap j≤q.source := by
  have := q.geometry j
  omega

theorem same (s t j : Nat) :
    q.matchesAt (live s) (live t) j=q.matchesAt (q.stream s) (q.stream t) j := by
  rw [Bool.eq_iff_iff,q.band,q.band]
  constructor <;> intro h i lo hi
  · rw [←lower s i hi,←lower t i hi];exact h i lo hi
  rw [lower s i hi,lower t i hi];exact h i lo hi

theorem reset (s j : Nat) : q.clear j (live s)=true ↔ 2^j ∣ s := by
  rw [←q.reset,Queue.Panel.clear,Queue.Panel.clear,q.band,q.band]
  constructor <;> intro h i lo hi
  · rw [←lower s i hi];exact h i lo hi
  rw [lower s i hi];exact h i lo hi

theorem touch (j : Nat) (w : Word) : q.touch (row j w) (4*j) := by
  rw [row,Queue.Panel.touch,reset,lower _ _ (left _),launch,scale]
  refine ⟨Nat.dvd_mul_right ..,?_⟩
  rw [q.active]
  have := (shape w).2
  exact decide_eq_true (by omega)

theorem clearance {j s t : Nat} (a : 0<t) (b : t≤2^j) (h : 2^j ∣ s+t) :
    q.First (live s) (q.clear j) t := by
  refine ⟨a,?_,?_⟩
  · rw [advance,reset]
    exact h
  intro u _ hi
  rw [advance,Bool.eq_false_iff,Ne,reset]
  intro g
  have f : 2^j ∣ t-u := by
    rw [show t-u=s+t-(s+u) by omega]
    exact Nat.dvd_sub h g
  have := Nat.le_of_dvd (by omega : 0<t-u) f
  omega

theorem restore {k s d : Nat} (a : 2^k ∣ s) (b : 0<d) (c : d≤2^k) :
    q.Restore (live d) k (live s) d := by
  have r := q.firstRestore a b c
  refine ⟨b,?_,?_⟩
  · dsimp only;rw [advance,same,←q.clock]
    exact r.2.1
  intro u hu hi
  dsimp only;rw [advance,same,←q.clock]
  exact r.2.2 u hu hi

end Rule30.Rotor.Front.Pair.Compass.Ring
