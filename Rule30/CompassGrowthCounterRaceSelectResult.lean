import Rule30.CompassGrowthCounterRaceSelectWall

/-!
The physical release bit and the independent lower countdown are
both necessary. Infinite silence and the first stationary report
are statements about the same unmodified input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
open Queue.Flare (lit)
open Stop (detector)

variable {x y i t : Nat} {b : Bool}

theorem early (a : t+14≤change (scale x)) :
    detector.fires (run (board x y b) t) ↔ detector.fires (run (rail y b) t) := by
  rw [Stop.fires,Stop.fires,lit,lit,ahead _ _ _ _ (by unfold right;omega),
    ahead _ _ _ _ (by unfold right;omega),ahead _ _ _ _ (by unfold right;omega),
    ahead _ _ _ _ (by unfold right;omega)]

theorem wins (l : y≤x) (h : spin b y=false) :
    detector.fires (run (board x y b) (due (scale y))) ∧
      ∀ t<due (scale y),¬detector.fires (run (board x y b) t) := by
  have g : due (scale y)+14≤change (scale x) := by unfold due scale change;omega
  exact ⟨(early g).mpr (sent y b h).1,fun t a f =>
    (sent y b h).2 t a ((early (by omega : t+14≤change (scale x))).mp f)⟩

theorem silent (h : Continues x y b) : ¬detector.eventually (board x y b) := by
  rintro ⟨t,q⟩
  by_cases a : change (scale x)≤t
  · apply (armed h).quiet
    exact ⟨t-change (scale x),by rwa [←run_add,Nat.add_sub_of_le a]⟩
  by_cases e : t+14≤change (scale x)
  · have g := (early e).mp q
    cases v : spin b y
    · have f : x<y := h.resolve_right (by rw [v];decide)
      exact (sent _ _ v).2 t (by unfold change scale at e;unfold due scale;omega) g
    exact held _ _ v ⟨_,g⟩
  rw [Stop.fires,lit,below h (by omega) (by decide),below h (by omega) (by decide),
    below h (by omega) (by decide),below h (by omega) (by decide)] at q
  exact dark (scale x) (t:=t) (d:=change (scale x)-t) (by omega) (by omega) q

theorem verdict (x y : Nat) (b : Bool) :
    detector.eventually (board x y b) ↔ y≤x ∧ spin b y=false := by
  constructor
  · intro e
    refine ⟨Nat.le_of_not_gt (fun h => silent (x:=x) (y:=y) (b:=b) (.inl h) e),?_⟩
    cases f : spin b y
    · rfl
    exact False.elim (silent (x:=x) (y:=y) (b:=b) (.inr f) e)
  exact fun g => ⟨_,(wins g.1 g.2).1⟩

theorem safe (l : t<due (scale y)) : ¬detector.fires (run (board x y b) t) := by
  intro h
  obtain ⟨u,v⟩ := (verdict x y b).mp ⟨t,h⟩
  exact (wins u v).2 _ l h

theorem opposite (y : Nat) (b : Bool) : spin (!b) y= !(spin b y) := by
  induction y with
  | zero => rfl
  | succ y ih => rw [spin,spin,ih]

theorem toggle (h : y≤x) (b : Bool) :
    let j := firstSite (commands y)
    let z := board x y b
    detector.eventually (Growth.replace z j (!b)) ↔ ¬detector.eventually z := by
  dsimp only
  rw [←isolated x y b (!b),verdict,verdict,opposite]
  cases spin b y <;> simp [h]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
