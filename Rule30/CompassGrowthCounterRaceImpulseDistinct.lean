import Rule30.CompassGrowthCounterRaceImpulseCode

/-!
The two operand fields have independently detectable
rightmost discrepancies. Reading them in the initial row
recovers both indices at any given size.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Grid (firstX firstY)
open Stop (detector)

variable {l : Layout} {n i j i' j' : Nat}

theorem Layout.rightmost (l : Layout) : Rightmost l.east ether l.ray := by
  refine ⟨?_,fun k h => l.aim.2 0 (Nat.zero_le _) _ (by omega)⟩
  intro e
  have p : run l.east l.day l.pin=run ether l.day l.pin := by
    apply light_cone
    intro k a _
    by_cases g : k=l.ray
    · rwa [g]
    exact l.aim.2 0 (Nat.zero_le _) _ (by unfold Layout.ray at *;omega)
  rw [l.aim.1,Layout.target,Growth.replace,if_pos rfl,l.off] at p
  contradiction

theorem westDiff (n j j' : Nat) (h : i<i') :
    (layout n i j).initial≠(layout n i' j').initial := by
  have a : 3^i<3^i' := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mpr h
  have p : timer n i<timer n i' := by unfold timer;omega
  let s := right (3*timer n i)
  have g : s<0 := by unfold s right change;omega
  intro e
  have w := congrFun e s
  rw [Layout.initial,Layout.initial,if_pos g,if_pos g] at w
  change lower (3*timer n i) s=lower (3*timer n i') s at w
  have r := leftFront (3*timer n i) (t:=0) (Nat.zero_le _)
  rw [run,run,Int.ofNat_zero,Int.add_zero] at r
  apply r.1
  exact w.trans ((under (3*timer n i')).2 0 (Nat.zero_le _) _ (by unfold s right change;omega))

theorem eastDiff (p : i≤n) (q : j≤n) (i' : Nat) (h : j<j') :
    (layout n i j).initial≠(layout n i' j').initial := by
  have a : 3^j<3^j' := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mpr h
  let s := (layout n i j).ray
  have g : 0≤s := by
    have e := (valid p q).bounds.1;unfold s Layout.ray;omega
  have b : (layout n i' j').ray<s := by
    dsimp only [s,Layout.ray,Layout.pin,Layout.day,Layout.base,layout,Rebound.pin,firstY]
    omega
  intro e
  have w := congrFun e s
  rw [Layout.initial,Layout.initial,if_neg (by omega),if_neg (by omega)] at w
  exact (layout n i j).rightmost.1 (w.trans ((layout n i' j').rightmost.2 _ b))

theorem faithful (p : i≤n) (q : j≤n) (u : i'≤n) (v : j'≤n)
    (h : code.row (Grid.input n i j)=code.row (Grid.input n i' j')) : i=i' ∧ j=j' := by
  rw [atInput p q,atInput u v] at h
  exact ⟨Nat.le_antisymm (Nat.le_of_not_gt fun l => westDiff n _ _ l h.symm)
    (Nat.le_of_not_gt fun l => westDiff n _ _ l h),
    Nat.le_antisymm (Nat.le_of_not_gt fun l => eastDiff u v _ l h.symm)
      (Nat.le_of_not_gt fun l => eastDiff p q _ l h)⟩

theorem realizes (w : Pulse.Word) : Grid.accepts w ↔ detects w := by
  rw [detects,encoded]
  exact simulation.correct (launch w)

theorem classification (w : Pulse.Word) : detects w ↔ Grid.snd w≤Grid.fst w := by
  rw [detects,encoded];exact hit (Grid.bounds w).1 (Grid.bounds w).2

theorem hardAlarm : ¬Ring.Peak.Color.regular detects :=
  Grid.nonregular Grid.block Grid.block (fun _ _ p _ q =>
    (realizes _).symm.trans ((Grid.realizes _).trans (Grid.hit p q)))

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
