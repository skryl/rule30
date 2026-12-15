import Rule30.CompassGrowthCounterRaceReboundOut

/-!
The X countdown cost is 858 ticks per unit. Its sole
zero test is at physical site −1. The original wave at
the first visit after that zero is now the smaller input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
open Stop (detector)

variable {m i : Nat} {z : Row}

theorem toward (z : Row) (b : i<m/3) :
    Follows .back (west m i) z .refill (west m i-1) 1 :=
  ⟨-1,by simp [issue,met,Nat.ne_of_lt b],by omega⟩

theorem arrive (z : Row) (m : Nat) :
    Follows .back (west m (m/3)) z .beginY 0 1 :=
  ⟨1,by simp [issue,met],by rw [westEnd];rfl⟩

theorem pay (z : Row) (m i : Nat) :
    Follows .refill (west m i-1) z .back (west m (i+1)) 857 :=
  ⟨-857,rfl,by rw [←westStep];omega⟩

theorem advanceBack (h : 0<m) (b : i≤m/3) (a : Front m (home m i) z) :
    Advances (back m i) (west m i) z := by
  unfold Advances
  by_cases e : i=m/3
  · subst i
    rw [again]
    refine ⟨1,0,arrive _ _,.beginY (Front.shrink (a.carry (homeEnd _))),a.safe ?_⟩
    rw [homeEnd]
    unfold next limit
    omega
  have l : i<m/3 := by omega
  rw [paid l]
  exact ⟨1,_,toward _ l,.refill l (a.after 1),a.safe (by unfold home limit;omega)⟩

theorem advanceRefill (b : i<m/3) (a : Front m (home m i+1) z) :
    Advances (refill m i) (west m i-1) z := by
  rw [Advances,filled]
  exact ⟨857,_,pay _ _ _,.back (by omega) b (a.carry (by unfold home;omega)),
    a.safe (by unfold home limit;omega)⟩

variable {c : State} {j : Int}

theorem At.advance (a : At c j z) (h : ¬done c) : Advances c j z := by
  cases a with
  | start => exact advanceRoot _ _
  | drain l => exact advanceDrain _ l
  | grow g => exact advanceGrow _ _ g
  | beginY g => exact advanceY g
  | debit b p g => exact advanceDebit b p g
  | credit b p g => exact advanceCredit b p g
  | back b p g => exact advanceBack b p g
  | refill p g => exact advanceRefill p g
  | stop => exact False.elim (h rfl)

def simulation : Two.Realizes program detector where
  Rel c z := ∃ j,At c j z
  finish := by
    rintro c z ⟨j,a⟩ h
    exact a.finish h
  advance := by
    rintro c z ⟨j,a⟩ h
    obtain ⟨k,r,o,b,g⟩ := a.advance h
    exact ⟨k,o.bounds.1,⟨r,b⟩,g⟩

theorem installed (x y : Nat) : simulation.Rel (root x y) (code.row (Growth.input x y)) :=
  ⟨0,by rw [encoded];exact .start _ _⟩

theorem realizes (x y : Nat) :
    Halts single done (root x y) ↔ detector.eventually (code.row (Growth.input x y)) :=
  simulation.correct (installed _ _)

theorem outcome (x y : Nat) :
    Halts single done (root x y) ↔ x=0 ∨ Cancel.Feedback.send (phase (x-1))=true := by
  rw [realizes,encoded]
  cases x with
  | zero =>
    rw [empty,iff_true_intro (Or.inl rfl),iff_true]
    exact ⟨_,((openWave y).alarm (Nat.zero_le _)).1⟩
  | succ n =>
    simp only [Nat.succ_ne_zero,false_or,Nat.add_sub_cancel]
    cases e : Cancel.Feedback.send (phase n)
    · exact iff_of_false (Xsilent (loaded n y) e) (by decide)
    exact iff_of_true ⟨_,(Xsignal (loaded n y) e).1⟩ rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
