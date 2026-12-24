import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDualPair

/-! Extract the eastern boundary of a record, without any restriction
on the six cells of the record itself. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair

private theorem stub {x : Row} {t : Nat} (h : agrees x base (site t+1)) :
    marked (put x t false) t false ∧ agrees x (put x t false) (site t+1) := by
  have g : agrees x (put x t false) (site t+1) :=
    fun i l => (after _ _ _ _ (by omega)).symm
  exact ⟨⟨fun i l => (g i l).symm.trans (h i l),stored _ _ _⟩,g⟩

theorem wait {x : Row} {t : Nat} (h : agrees x base (site t+1)) (i : Nat) (l : i<t) :
    gate x i=idle i := by
  obtain ⟨u,v⟩ := stub h
  have g := cone v i
  unfold site at g
  rw [←waiting u i l,sensors,sensors]
  exact Prod.ext (g _ (by omega)) (g _ (by omega))

theorem boundary {x : Row} {t : Nat} (h : agrees x base (site t+1))
    (i m : Nat) (l : t=i+m+1) :
    flank (Rule30.run x i) (site t+↑i)=(read base i (2*m+1),read base i (2*m)) := by
  obtain ⟨u,v⟩ := stub h
  have g := cone v i
  rw [←neighbours u i m l,flank,flank,g _ (by omega),g _ (by omega)]

theorem blankField {x : Row} {t : Nat} (h : agrees x base (site t+1))
    (i : Nat) (l : i+5≤t) :
    flank (Rule30.run x i) (site t+↑i)=(false,false) := by
  obtain ⟨u,v⟩ := stub h
  have g := cone v i
  rw [←openField u i l,flank,flank,g _ (by omega),g _ (by omega)]

theorem endField {x : Row} {t : Nat} (h : agrees x base (site t+1))
    (s : Bool) (a : t%2=if s then 1 else 0) (i : Nat) (l : i+4=t) :
    let u (k : Nat) := flank (Rule30.run x k) (site t+↑k)
    u i=(true,true) ∧ u (i+1)=(false,!s) ∧
      u (i+2)=(true,s) ∧ u (i+3)=(!s,false) := by
  dsimp only
  rw [boundary h i 3 (by omega),boundary h (i+1) 2 (by omega),
    boundary h (i+2) 1 (by omega),boundary h (i+3) 0 (by omega),
    readBase,readBase,readBase,readBase]
  cases s
  · change t%2=0 at a
    rw [if_neg (show ¬i%2=1 by omega),if_pos (show (i+1)%2=1 by omega),
      if_neg (show ¬(i+2)%2=1 by omega),if_pos (show (i+3)%2=1 by omega)]
    exact ⟨rfl,rfl,rfl,rfl⟩
  change t%2=1 at a
  rw [if_pos (show i%2=1 by omega),if_neg (show ¬(i+1)%2=1 by omega),
    if_pos (show (i+2)%2=1 by omega),if_neg (show ¬(i+3)%2=1 by omega)]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair
