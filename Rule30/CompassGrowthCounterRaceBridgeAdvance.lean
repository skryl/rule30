import Rule30.CompassGrowthCounterRaceBridgePayment

/-!
All post-wave transfers use unit moves. An ordinary zero
exit is followed by a bonus increment carrying one pebble
286 sites in 286 ticks. The next leg is one unit longer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
open ForwardLoom.Scale (detector)

variable {i q : Nat} {c : State} {f : Place}
  (p : Int) (d : Bool) (z : Row)

theorem back_read (h : i<q) :
    Follows (.back d) (reading d p q i) z (.give d) (loading d p q i) 1 := by
  refine ⟨.walk d,?_,walked d p q (286*i) 1⟩
  rw [issue,route,←arrived,seen,decide_eq_false (by omega)]
  rfl

theorem give_write (q i : Nat) :
    Follows (.give d) (loading d p q i) z (.back d) (reading d p q (i+1)) 285 := by
  refine ⟨.walk d,rfl,?_⟩
  rw [loading,reading,walked,show 286*i+1+285=286*(i+1) by omega]

theorem back_zero (q : Nat) :
    Follows (.back d) (reading d p q q) z (.more d) (aligned d p (286*q)) 1 := by
  refine ⟨.stay,?_,rfl⟩
  rw [issue,route,←arrived,seen,decide_eq_true rfl]
  rfl

theorem bonus_write (q : Nat) :
    Follows (.more d) (aligned d p (286*q)) z (.back (!d))
      (reading (!d) (goal d p (q+1)) (q+1) 0) 286 := by
  refine ⟨.carry d,rfl,?_⟩
  rw [carried,show 286*q+286=286*(q+1) by omega,reverse]

variable {z}

theorem backStep (l : i≤q) (a : ¬detector.eventually z) :
    Advances (back d q i) (reading d p q i) z := by
  unfold Advances
  by_cases e : i=q
  · subst i
    rw [more_step]
    exact ⟨1,_,back_zero _ _ _ _,.more (later a _),fun u _ b => a ⟨u,b⟩⟩
  have h : i<q := by omega
  rw [back_step _ h]
  exact ⟨1,_,back_read _ _ _ h,.give h (later a _),fun u _ b => a ⟨u,b⟩⟩

theorem giveStep (l : i<q) (a : ¬detector.eventually z) :
    Advances (give d q i) (loading d p q i) z := by
  rw [Advances,give_step]
  exact ⟨285,_,give_write _ _ _ _ _,.back (by omega) (later a _),fun u _ b => a ⟨u,b⟩⟩

theorem bonusStep (q : Nat) (a : ¬detector.eventually z) :
    Advances (more d q) (aligned d p (286*q)) z := by
  rw [Advances,bonus_step]
  exact ⟨286,_,bonus_write _ _ _ _,.back (Nat.zero_le _) (later a _),fun u _ b => a ⟨u,b⟩⟩

theorem At.advance (h : At c f z) (l : ¬done c) : Advances c f z := by
  cases h with
  | down a e => exact firstStep a e
  | pair a e => exact pairStep a e
  | spend a e => exact spendStep a e
  | grant a e => exact grantStep a e
  | back e a => exact backStep _ _ e a
  | give e a => exact giveStep _ _ e a
  | more a => exact bonusStep _ _ _ a
  | stop => exact False.elim (l rfl)

theorem At.finish (h : At c f z) (l : done c) : detector.eventually z := by
  rw [live] at l
  cases h with
  | stop a => exact a
  | spend => dsimp only [Bridge.spend] at l;split at l <;> cases l
  | _ => cases l

def simulation : Two.Realizes program detector where
  Rel c z := ∃ f,At c f z
  finish := by
    rintro c z ⟨_,h⟩ l
    exact h.finish l
  advance := by
    rintro c z ⟨f,h⟩ l
    obtain ⟨k,r,o,g,b⟩ := h.advance l
    exact ⟨k,o.timing.1,⟨r,g⟩,b⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
