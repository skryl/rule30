import Rule30.CompassGrowthCounterRaceGridInvariant

/-!
The first and later starting samples use distinct dates.
The eastbound taps and credits coincide once the first unit
has been paid. At terminal contact the actual zero selects
a return, a stop or an endless branch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
open Rebound (digit nextDigit)

variable {b : Board} {x m i : Nat}

theorem enterY (a : Room b x m) :
    Follows .enter (east x) (b.atTick (b.date x m)) (.debit 1) (spot x 1) 293 :=
  ⟨268,by simp [issue,a.entry],rfl⟩

theorem startY (a : Room b 0 m) :
    Follows .beginY 0 (b.atTick (b.date 0 m+25)) (.debit 1) (spot 0 1) 268 :=
  ⟨268,by simp [issue,a.start],rfl⟩

theorem through (a : Room b x m) (l : i<m) (g : digit i≠2) :
    Follows (.debit (digit i)) (spot x i) (b.atTick (check b x m i))
      (.debit (digit (i+1))) (spot x (i+1)) 286 := by
  have e : nextDigit (digit i)=digit (i+1) := by apply Fin.ext;dsimp [nextDigit,digit];omega
  exact ⟨286,by simp [issue,check,a.test (Nat.le_of_lt l),Nat.ne_of_lt l,g,e],updated ..⟩

theorem grant (a : Room b x m) (l : i<m) (g : digit i=2) :
    Follows (.debit (digit i)) (spot x i) (b.atTick (check b x m i))
      .credit (spot x i+1) 1 :=
  ⟨1,by simp [issue,check,a.test (Nat.le_of_lt l),Nat.ne_of_lt l,g],rfl⟩

theorem granted (a : Room b x m) (l : i<m) (g : digit i=2) :
    Follows .credit (spot x i+1) (b.atTick (check b x m i+1))
      (.debit (digit (i+1))) (spot x (i+1)) 285 := by
  have b : i%3=2 := congrArg Fin.val g
  have e : digit (i+1)=0 := by apply Fin.ext;dsimp [digit];omega
  exact ⟨285,by simp [issue,check,a.written l,e],by rw [←updated];omega⟩

theorem away (a : Room b x m) (g : digit m=0) :
    Follows (.debit (digit m)) (spot x m) (b.atTick (check b x m m))
      .back (reach x m 0) 17 :=
  ⟨17,by simp [issue,check,a.test (Nat.le_refl _),g],turnAt _ _ g⟩

theorem accept (a : Room b x m) (g : digit m=1) :
    Follows (.debit (digit m)) (spot x m) (b.atTick (check b x m m))
      .stop (spot x m) 1 :=
  ⟨0,by simp [issue,check,a.test (Nat.le_refl _),g,choose],Int.add_zero _⟩

theorem reject (a : Room b x m) (g : digit m=2) :
    Follows (.debit (digit m)) (spot x m) (b.atTick (check b x m m))
      .grow (spot x m) 1 :=
  ⟨0,by simp [issue,check,a.test (Nat.le_refl _),g,choose],Int.add_zero _⟩

theorem toward (z : Row) (l : i<quote x m) :
    Follows .back (reach x m i) z .refill (reach x m i-1) 1 :=
  ⟨-1,by simp [issue,meet,Nat.ne_of_lt l],by omega⟩

theorem pay (z : Row) (x m i : Nat) :
    Follows .refill (reach x m i-1) z .back (reach x m (i+1)) 857 :=
  ⟨-857,rfl,by unfold reach;omega⟩

theorem arrive (z : Row) (x m : Nat) :
    Follows .back (reach x m (quote x m)) z .beginY 0 1 :=
  ⟨1,by simp [issue,meet],by unfold reach;omega⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
