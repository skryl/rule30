import Rule30.CompassGrowthCounterRaceReboundEntry

/-!
A raw debit, and an extra credit on every third success.
The three possible residues at exhaustion select three
different fixed correction distances.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound

variable {m i : Nat} {z : Row}

theorem outbound (a : Front m 25 z) (h : 0<m) :
    Follows .beginY 0 z (.debit 1) (out 1) 268 :=
  ⟨268,by simp [issue,a.first,Nat.ne_of_gt h],rfl⟩

theorem ending (a : Front 0 25 z) : Follows .beginY 0 z .stop 0 1 :=
  ⟨0,by simp [issue,a.first],rfl⟩

theorem advanceY (a : Front m 25 z) : Advances (beginY m) 0 z := by
  unfold Advances
  by_cases e : m=0
  · subst m
    rw [stopY]
    exact ⟨1,0,ending a,.stop ⟨0,(a.alarm (by decide)).1⟩,a.safe (by decide)⟩
  have h : 0<m := by omega
  rw [firstY h]
  exact ⟨268,_,outbound a h,.debit (by decide) h (a.after 268),a.safe (by unfold limit;omega)⟩

theorem through (a : Front m (scan i) z) (l : i<m) (g : digit i≠2) :
    Follows (.debit (digit i)) (out i) z (.debit (digit (i+1))) (out (i+1)) 286 := by
  have e : nextDigit (digit i)=digit (i+1) := by apply Fin.ext;dsimp [nextDigit,digit];omega
  exact ⟨286,by simp [issue,outPin,a.test (Nat.le_of_lt l),Nat.ne_of_lt l,g,e],outStep _⟩

theorem grant (a : Front m (scan i) z) (l : i<m) (g : digit i=2) :
    Follows (.debit (digit i)) (out i) z .credit (out i+1) 1 :=
  ⟨1,by simp [issue,outPin,a.test (Nat.le_of_lt l),Nat.ne_of_lt l,g],rfl⟩

theorem away (a : Front m (scan m) z) :
    Follows (.debit (digit m)) (out m) z .back (west m 0) (ticket (digit m)).lag :=
  ⟨(ticket (digit m)).displacement,by simp [issue,outPin,a.test (Nat.le_refl _)];rfl,outHome _⟩

theorem granted (a : Front m (scan i) z) (l : i<m) (g : digit i=2) :
    Follows .credit (out i+1) (step z) (.debit (digit (i+1))) (out (i+1)) 285 := by
  have b : i%3=2 := congrArg Fin.val g
  have e : digit (i+1)=0 := by apply Fin.ext;dsimp [digit];omega
  exact ⟨285,by simp [issue,outNext,(a.paid l).1,e],by rw [←outStep];omega⟩

theorem advanceDebit (h : 0<i) (l : i≤m) (a : Front m (scan i) z) :
    Advances (debit m i) (out i) z := by
  unfold Advances
  by_cases b : i=m
  · subst i
    rw [turn]
    refine ⟨_,_,away a,.back h (Nat.zero_le _) (a.carry (scanHome m)),a.safe ?_⟩
    rw [scanHome]
    unfold home limit
    omega
  have r : i<m := by omega
  by_cases e : digit i=2
  · rw [give r e]
    exact ⟨1,_,grant a r e,.credit e r a,a.safe (by unfold scan limit;omega)⟩
  rw [skip r e]
  exact ⟨286,_,through a r e,.debit (by omega) r (a.carry (scanStep i)),
    a.safe (by unfold scan limit;omega)⟩

theorem advanceCredit (g : digit i=2) (l : i<m) (a : Front m (scan i) z) :
    Advances (credit m i) (out i+1) (step z) := by
  rw [Advances,earned m g]
  refine ⟨285,_,granted a l g,.debit (by omega) l ?_,?_⟩
  · exact (a.after 1).carry (by unfold scan;omega)
  exact (a.after 1).safe (by unfold scan limit;omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
