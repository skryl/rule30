import Rule30.CompassGrowthCounterRaceShield

/-!
The upper pulse wins exactly for Y ≤ X. Otherwise the lower
discrepancy installs the high marker, giving an indefinitely
reusable growth socket. The stationary alarm is checked at every tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Queue.Flare (lit)
open Stop (detector)

variable {x y : Nat}

theorem early {t : Nat} (a : t+14≤change x) :
    detector.fires (run (seed x y) t) ↔ lit (run (upper y) t) := by
  rw [Stop.fires,lit,lit,above x y t (by unfold right;omega),
    above x y t (by unfold right;omega),above x y t (by unfold right;omega),
    above x y t (by unfold right;omega)]

theorem wins (h : y≤x) :
    detector.fires (run (seed x y) (due y)) ∧
      ∀ t<due y, ¬detector.fires (run (seed x y) t) := by
  have e : due y+14≤change x := by unfold due change;omega
  exact ⟨(early e).mpr (arrival y).1,
    fun t l f => (arrival y).2 _ l ((early (by omega : t+14≤change x)).mp f)⟩

theorem quiet (h : x<y) : ¬detector.eventually (seed x y) := by
  rintro ⟨t,q⟩
  by_cases a : change x≤t
  · apply (armed h).quiet
    exact ⟨t-change x,by rwa [←run_add,Nat.add_sub_of_le a]⟩
  by_cases e : t+14≤change x
  · exact (arrival y).2 t (by unfold change at e;unfold due;omega) ((early e).mp q)
  rw [Stop.fires,lit,beneath h (by omega) (by decide),beneath h (by omega) (by decide),
    beneath h (by omega) (by decide),beneath h (by omega) (by decide)] at q
  exact dark x (t:=t) (d:=change x-t) (by omega) (by omega) q

theorem verdict (x y : Nat) : detector.eventually (seed x y) ↔ y≤x := by
  exact ⟨fun h => Nat.le_of_not_gt (fun l => quiet l h),fun l => ⟨_,(wins l).1⟩⟩

theorem safe {t : Nat} (l : t<due y) : ¬detector.fires (run (seed x y) t) := by
  by_cases a : y≤x
  · exact (wins a).2 t l
  exact fun f => quiet (by omega : x<y) ⟨t,f⟩

theorem reset (h : x<y) :
    Rightmost (run (seed x y) (change x)) (run (upper y) (change x)) 11 := by
  have l : right x+↑(change x)=11 := by unfold right;omega
  constructor
  · rw [beneath h (Nat.le_refl _) (by decide),
      before _ _ (by unfold head change;omega)]
    rw [←l]
    exact (leftFront x (Nat.le_refl _)).1
  exact fun i e => above _ _ _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
