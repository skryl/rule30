import Rule30.CompassGrowthCounterRaceImpulseWatch

/-!
The only changes to the timing of Grid are the extra first
sweep waits. The first BACK command switches to ordinary
timing. The same debit and credit orders serve both speeds.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Grid (Board spot reach)
open Rebound (digit nextDigit)

variable {l : Layout} {b : Board} {x m i k : Nat} {f : Bool}

theorem Valid.enter (a : Valid l) :
    Follows l.dock true .enter (Grid.east l.x) (l.row 0)
      true (.debit 1) (spot l.x 1) 579 := by
  refine ⟨rfl,268,?_,rfl⟩
  have h := a.opening
  unfold Layout.read at h
  rw [issue,Grid.issue,h];rfl

theorem Visit.enter (a : Visit l b 0 m k false) :
    Follows l.dock false .beginY 0 (l.row (l.fast (b.date 0 m+25)))
      false (.debit 1) (spot 0 1) 268 := by
  have h := a.start
  unfold Layout.read at h
  exact ⟨rfl,268,by simp [issue,Grid.issue,h,extra],rfl⟩

theorem Visit.through (a : Visit l b x m k f) (h : i<m) (e : digit i≠2) :
    Follows l.dock f (.debit (digit i)) (spot x i) (l.row (test l b m i f))
      f (.debit (digit (i+1))) (spot x (i+1)) (286+extra f) := by
  have r := a.raw (Nat.le_of_lt h)
  unfold Layout.read at r
  have g : nextDigit (digit i)=digit (i+1) := by apply Fin.ext;dsimp [nextDigit,digit];omega
  exact ⟨rfl,286,by simp [issue,Grid.issue,e,r,Nat.ne_of_lt h,g],Grid.updated ..⟩

theorem Visit.grant (a : Visit l b x m k f) (h : i<m) (e : digit i=2) :
    Follows l.dock f (.debit (digit i)) (spot x i) (l.row (test l b m i f))
      f .credit (spot x i+1) 1 := by
  have r := a.raw (Nat.le_of_lt h)
  unfold Layout.read at r
  exact ⟨rfl,1,by simp [issue,Grid.issue,e,r,Nat.ne_of_lt h],rfl⟩

theorem Visit.granted (a : Visit l b x m k f) (h : i<m) (e : digit i=2) :
    Follows l.dock f .credit (spot x i+1) (l.row (test l b m i f+1))
      f (.debit (digit (i+1))) (spot x (i+1)) (285+extra f) := by
  have r := a.written h
  unfold Layout.read at r
  have p : i%3=2 := congrArg Fin.val e
  have g : digit (i+1)=0 := by apply Fin.ext;dsimp [digit];omega
  exact ⟨rfl,285,by simp [issue,Grid.issue,r,g],by rw [←Grid.updated];omega⟩

theorem Visit.returning (a : Visit l b x m k f) (e : digit m=0) :
    Follows l.dock f (.debit (digit m)) (spot x m) (l.row (test l b m m f))
      false .back (reach x m 0) 17 := by
  have r := a.raw (Nat.le_refl _)
  unfold Layout.read at r
  exact ⟨rfl,17,by simp [issue,Grid.issue,r,e],Grid.turnAt _ _ e⟩

theorem Visit.accept (a : Visit l b x m k f) (e : digit m=1) :
    Follows l.dock f (.debit (digit m)) (spot x m) (l.row (test l b m m f))
      f .stop (spot x m) 1 := by
  have r := a.raw (Nat.le_refl _)
  unfold Layout.read at r
  exact ⟨rfl,0,by simp [issue,Grid.issue,r,e,Grid.choose],Int.add_zero _⟩

theorem Visit.reject (a : Visit l b x m k f) (e : digit m=2) :
    Follows l.dock f (.debit (digit m)) (spot x m) (l.row (test l b m m f))
      f .grow (spot x m) 1 := by
  have r := a.raw (Nat.le_refl _)
  unfold Layout.read at r
  exact ⟨rfl,0,by simp [issue,Grid.issue,r,e,Grid.choose],Int.add_zero _⟩

theorem toward (o : Int) (z : Row) (h : i<Grid.quote x m) :
    Follows o false .back (reach x m i) z false .refill (reach x m i-1) 1 :=
  ⟨rfl,-1,by simp [issue,Grid.issue,Grid.meet,Nat.ne_of_lt h],by omega⟩

theorem pay (o : Int) (z : Row) (x m i : Nat) :
    Follows o false .refill (reach x m i-1) z false .back (reach x m (i+1)) 857 :=
  ⟨rfl,-857,rfl,by unfold reach;omega⟩

theorem arrive (o : Int) (z : Row) (x m : Nat) :
    Follows o false .back (reach x m (Grid.quote x m)) z false .beginY 0 1 :=
  ⟨rfl,1,by simp [issue,Grid.issue,Grid.meet],by unfold reach;omega⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
