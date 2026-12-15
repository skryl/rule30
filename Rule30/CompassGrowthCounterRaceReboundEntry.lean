import Rule30.CompassGrowthCounterRaceReboundInvariant

/-!
The startup bit at 11 selects a physical field. The lower
probe supplies every later X test and the physical choice at
its terminal. The upper wave is free to be any size.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
open Stop (detector)
open Cancel.Feedback (visit send)

variable {x y n i : Nat} {z : Row}

theorem enterY (y : Nat) : Follows .enter 0 (seed 0 y) .beginY 0 25 :=
  ⟨0,by simp [issue,entry],rfl⟩

theorem enterX (n y : Nat) : Follows .enter 0 (seed (n+1) y) (.drain 0) 0 424 :=
  ⟨0,by simp [issue,entry],rfl⟩

theorem advanceRoot (x y : Nat) : Advances (root x y) 0 (seed x y) := by
  cases x with
  | zero =>
    rw [Advances,goY]
    refine ⟨25,0,enterY y,?_,?_⟩
    · rw [empty]
      exact .beginY ((openWave y).after 25)
    rw [empty]
    exact (openWave y).safe (by unfold limit;omega)
  | succ n =>
    rw [Advances,goX]
    refine ⟨424,0,enterX _ _,.drain (Nat.zero_le _),?_⟩
    exact fun t h => Xsafe (loaded n y) (by unfold visit Cancel.base;omega)

theorem moreX (l : i<n) (y : Nat) :
    Follows (.drain (phase i)) 0 (run (seed (n+1) y) (visit 0 i)) (.drain (phase (i+1))) 0 11 :=
  ⟨0,by simp [issue,(Xbits (loaded n y) (Nat.le_of_lt l)).1,Nat.ne_of_lt l,phase,
    Cancel.Feedback.next],rfl⟩

theorem lastX (n y : Nat) :
    Follows (.drain (phase n)) 0 (run (seed (n+1) y) (visit 0 n))
      (if send (phase n) then .stop else .grow) 0 1 := by
  obtain ⟨b,c⟩ := Xbits (loaded n y) (Nat.le_refl _)
  exact ⟨0,by simp [issue,b,c,phase],rfl⟩

theorem advanceDrain (y : Nat) (a : i≤n) :
    Advances (drain n i y) 0 (run (seed (n+1) y) (visit 0 i)) := by
  unfold Advances
  have g := loaded n y
  by_cases l : i=n
  · subst i
    have p := lastX n y
    have r : ∀t<1,¬detector.fires (run (run (seed (n+1) y) (visit 0 n)) t) := by
      intro t h
      rw [←run_add]
      exact Xsafe g (by omega)
    cases e : send (phase n)
    · rw [growX e]
      rw [if_neg (by simp [e])] at p
      refine ⟨1,0,p,.grow ?_,r⟩
      rw [←run_add]
      exact March.later (Xsilent g e) _
    rw [stopX e]
    rw [if_pos e] at p
    refine ⟨1,0,p,.stop ⟨19,?_⟩,r⟩
    rw [←run_add,←run_add,show visit 0 n+1+19=visit 0 n+20 by omega]
    exact (Xsignal g e).1
  have b : i<n := by omega
  rw [paidX b]
  refine ⟨11,0,moreX b y,?_,?_⟩
  · rw [←run_add,show visit 0 i+11=visit 0 (i+1) by unfold visit;omega]
    exact .drain (by omega)
  intro t h
  rw [←run_add]
  exact Xsafe g (by unfold visit;omega)

theorem advanceGrow (x y : Nat) (a : ¬detector.eventually z) :
    Advances (grow x y) 0 z :=
  ⟨1,0,⟨0,rfl,rfl⟩,.grow (March.later a 1),fun t _ h => a ⟨t,h⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
