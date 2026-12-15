import Rule30.CompassGrowthCounterRaceReboundHome

/-!
For positive X the same reader stays at zero. It follows
every physical probe, including the choice to halt or keep
incrementing the emptied register.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
open Cancel.Feedback (visit send)
open Stop (detector)

variable {n i : Nat}

theorem checks (y : Nat) (l : i≤n) :
    Seen (input (n+1) y) (visit 0 i) (drain n i y) 0 := by
  induction i with
  | zero =>
    refine (opened (n+1) y).step (k:=424) (fun h => by cases h) (goX _ _) ?_
    rw [startRow,run]
    exact enterX _ _
  | succ i ih =>
    rw [show visit 0 (i+1)=visit 0 i+11 by unfold visit;omega]
    refine (ih (by omega)).step (fun h => by cases h) (paidX (by omega : i<n) _) ?_
    rw [startRow]
    exact moreX (by omega) _

theorem stops (y : Nat) (b : send (phase n)=true) :
    Seen (input (n+1) y) (visit 0 n+1) (halt y) 0 ∧
    detector.fires (run (input (n+1) y).row (visit 0 n+20)) ∧
    ∀k<visit 0 n+20,¬detector.fires (run (input (n+1) y).row k) := by
  constructor
  · refine (checks y (Nat.le_refl _)).step (fun h => by cases h) (stopX b y) ?_
    rw [startRow]
    have u := lastX n y
    rw [if_pos b] at u
    exact u
  simp only [input,encoded]
  exact Xsignal (loaded _ _) b

theorem increments (y : Nat) (b : send (phase n)=false) (k : Nat) :
    Seen (input (n+1) y) (visit 0 n+1+k) (grow k y) 0 := by
  induction k with
  | zero =>
    refine (checks y (Nat.le_refl _)).step (fun h => by cases h) (growX b y) ?_
    rw [startRow]
    have u := lastX n y
    rw [if_neg (by simp [b])] at u
    exact u
  | succ k ih =>
    rw [←Nat.add_assoc]
    exact ih.step (fun h => by cases h) (activeX _ _) ⟨0,rfl,rfl⟩

theorem report (m : Nat) :
    detector.fires (run (input 0 m).row (limit m)) ∧
    ∀t<limit m,¬detector.fires (run (input 0 m).row t) := by
  simp only [input,encoded,empty]
  exact (openWave m).alarm (Nat.zero_le _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
