import Rule30.CompassGrowthCounterRaceRelayInvariant

/-!
Every nonhalt instruction advances by the positive, bounded
lag of the actual observer. There is no stationary report
anywhere in the corresponding half-open interval.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
open ForwardLoom.Scale (detector)

variable {m n y i : Nat} {b : Bool} {p : Int} {z : Row} {s : Phase}

theorem firstStep (h : n≤m) (l : i≤amount n b) :
    Advances (port m n) (down (amount n b) i) (draining i) (run (physical m n b) (11*i)) := by
  unfold Advances
  by_cases e : i=amount n b
  · subst i
    rw [empty_step]
    refine ⟨1,checking _ 0,drain_zero _ (last h),?_,?_⟩
    · rw [←run_add]
      exact .back (.test h (Nat.zero_le _))
    intro u hu
    rw [←run_add]
    exact quiet h (by unfold finish;omega)
  have t : i<amount n b := by omega
  rw [down_step t]
  refine ⟨1,writing i,drain_read i (positive t),?_,?_⟩
  · rw [←run_add];exact .credit h t
  intro u hu
  rw [←run_add]
  exact quiet h (by unfold finish;omega)

theorem creditStep (h : n≤m) (l : i<amount n b) :
    Advances (port m n) (creditAt (amount n b) i) (writing i) (run (physical m n b) (11*i+1)) := by
  rw [Advances,credit_step]
  refine ⟨10,draining (i+1),drain_write i (credit l),?_,?_⟩
  · rw [←run_add,show 11*i+1+10=11*(i+1) by omega];exact .down h (by omega)
  intro u hu
  rw [←run_add]
  exact quiet h (by unfold finish;omega)

theorem close_step (a : Leg p s y y z) : Advances p (back s y y) (checking y y) z := by
  have g : ∀u<1,¬detector.fires (run z u) := fun _ l => a.silent (by omega)
  unfold Advances
  cases a with
  | @test m n i b h l =>
    rw [decision,parity_amount]
    cases b
    · rw [Bool.not_false,grow_step]
      exact ⟨1,writing _,back_zero _ (.test true) _ _,.bonus (later (later (forever h) _) _),g⟩
    rw [Bool.not_true,stop_step]
    refine ⟨1,writing _,back_zero _ (.test false) _ _,.stop ?_,g⟩
    rw [←run_add,show epoch (amount n true) (amount n true)+1=finish (amount n true)
      by unfold epoch finish;omega]
    exact trigger h
  | @grow p d y i z l q =>
    rw [move_step]
    exact ⟨1,writing _,back_zero _ (.move d) _ _,.bonus (later q _),g⟩

theorem backStep (a : Leg p s y i z) : Advances p (back s y i) (checking y i) z := by
  by_cases e : i=y
  · subst i;exact close_step a
  have l : i<y := Nat.lt_of_le_of_ne a.bound e
  rw [Advances,back_step _ l]
  exact ⟨1,giving y i,back_read _ _ _ l,.give a l,fun _ _ => a.silent (by omega)⟩

theorem giveStep (a : Leg p s y i z) (l : i<y) :
    Advances p (give s y i) (giving y i) (run z 1) := by
  rw [Advances,give_step]
  refine ⟨10,checking y (i+1),back_write _ _ _ _ _,?_,?_⟩
  · rw [←run_add];exact .back (a.next l)
  intro u hu
  rw [←run_add]
  exact a.silent (by omega)

theorem bonusStep (p : Int) (d : Bool) (y : Nat) (q : ¬detector.eventually z) :
    Advances p (bonus d y) (writing y) z := by
  rw [Advances,bonus_step]
  exact ⟨11,checking (y+1) 0,increase _ _ _ _,.back (.grow (Nat.zero_le _) (later q _)),
    fun u _ f => q ⟨u,f⟩⟩

variable {c : State} {a : Teams}

theorem At.advance (f : At p c a z) (l : ¬done c) : Advances p c a z := by
  cases f with
  | down h e => exact firstStep h e
  | credit h e => exact creditStep h e
  | back a => exact backStep a
  | give a e => exact giveStep a e
  | bonus q => exact bonusStep _ _ _ q
  | stop => exact False.elim (l rfl)

theorem At.finish (f : At p c a z) (l : done c) : detector.eventually z := by
  rw [live] at l
  cases f with
  | stop q => exact q
  | _ => cases l

def simulation : Two.Realizes program detector where
  Rel c z := ∃ p a,At p c a z
  finish := by
    rintro c z ⟨_,_,f⟩ l
    exact f.finish l
  advance := by
    rintro c z ⟨p,a,f⟩ l
    obtain ⟨k,r,o,g,q⟩ := f.advance l
    exact ⟨k,o.timing.1,⟨p,r,g⟩,q⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
