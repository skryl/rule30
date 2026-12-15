import Rule30.CompassGrowthCounterRaceGridLanguage

/-!
The lower field depends on the first index only. The upper
field starts with 858X ordinary ether sites followed by the
same Y word at a translated position. Both operands can be
recovered from the initial Rule 30 row on the grid.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid

variable {b c : Board} {n i j x y : Nat}

theorem lower (n i j j' : Nat) (p : Int) (l : p<0) :
    (board n i j).initial p=(board n i j').initial p := by
  simp only [Board.initial,March.physical,Race.seed,if_pos l]
  rfl

theorem Fit.padding (a : Fit b n i j x y) (p : Int) (l : 0≤p) (h : p<east x) :
    b.initial p=ether p := by
  have g := a.level
  rw [Board.initial,March.physical,Race.seed,if_neg (by omega),upper,
    if_pos (by unfold head;unfold east at h;omega)]

theorem Fit.translated (a : Fit b n i j x y) (p : Int) (l : 0≤p) :
    b.initial (east x+p)=upper (3*y) p := by
  have g := a.level
  rw [Board.initial,March.physical,Race.seed,if_neg (by unfold east;omega)]
  unfold upper
  split
  · rw [if_pos (by unfold head east at *;omega)]
    apply Queue.Flare.same
    unfold east;omega
  rw [if_neg (by unfold head east at *;omega),decide_eq_decide]
  unfold head east
  omega

private theorem westDiff (l : b.h<c.h) : b.initial≠c.initial := by
  intro e
  have g := leftFront (3*b.h) (t:=0) (Nat.zero_le _)
  rw [run,run,Int.ofNat_zero,Int.add_zero] at g
  apply g.1
  have p := congrFun e (right (3*b.h))
  rw [Board.initial,Board.initial,March.physical,March.physical,Race.seed,seed,
    if_pos (by unfold right change;omega),if_pos (by unfold right change;omega)] at p
  rw [p]
  exact (under (3*c.h)).2 0 (Nat.zero_le _) _ (by unfold right change;omega)

private theorem eastDiff (l : b.u<c.u) : b.initial≠c.initial := by
  intro e
  have g := congrFun e (head (3*c.u)+2)
  rw [Board.initial,Board.initial,March.physical,March.physical,
    Race.blank _ _ _ (by unfold head;omega),Race.seed,if_neg (by unfold head;omega),
    upper,if_neg (by omega),decide_eq_true (by omega)] at g
  contradiction

theorem faithful (e : b.initial=c.initial) : b=c := by
  have x : b.h=c.h := by
    rcases Nat.lt_trichotomy b.h c.h with l|l|l
    · exact False.elim (westDiff l e)
    · exact l
    exact False.elim (westDiff l e.symm)
  have y : b.u=c.u := by
    rcases Nat.lt_trichotomy b.u c.u with l|l|l
    · exact False.elim (eastDiff l e)
    · exact l
    exact False.elim (eastDiff l e.symm)
  cases b;cases c;congr

theorem different {i' j' : Nat} (e : (board n i j).initial=(board n i' j').initial) :
    i=i' ∧ j=j' := by
  have g := faithful e
  have p := congrArg Board.h g
  have q := congrArg Board.u g
  dsimp [board,firstY,firstX] at p q
  constructor
  · exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (a:=3) (by decide)).mp (by omega))
      ((Nat.pow_le_pow_iff_right (a:=3) (by decide)).mp (by omega))
  exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (a:=3) (by decide)).mp (by omega))
      ((Nat.pow_le_pow_iff_right (a:=3) (by decide)).mp (by omega))

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
