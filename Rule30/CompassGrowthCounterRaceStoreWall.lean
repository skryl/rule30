import Rule30.CompassGrowthCounterRaceStoreCell

/-!
A single mode bit distinguishes the very first pass from later
ones. The previous remainder need not be stored. Check the fixed
thirteen possible offsets of the preceding end mark. Only an
empty stack can expose that mark.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store

def room (w : Row) (b : Int) (later : Bool) (r : Fin 13) (i j : Nat) :=
  if later then decide (∀ v : Fin 13, valid w b (some v) r i j=true)
  else valid w b none r i j

def openCell (w : Row) (b : Int) (later : Bool) (r : Fin 13) (i j : Nat) :=
  bitAt w b (age i j) && room w b later r i j

variable {p s m y i j : Nat} {prev : Option (Fin 13)} {z : Row}

theorem clear {v : Fin 13} (a : Pass p s m y (some v) z) (e : i+j<y/13) (u : Fin 13) :
    valid (run z (date p m y i)) (edge p+↑(date p m y i)) (some u) (phase y) i j=true := by
  obtain ⟨n,o,h,_⟩ := a.entry
  let k := n+182*(y/13-i-j)+u.val-v.val
  have f : visit p k+1+rim (some u) (phase y) i j=date p m y i := by
    dsimp [rim,phase,date,visit,refill,k]
    omega
  rw [valid,bitAt,read a.high f]
  simp only [Option.isSome_some,if_true]
  rw [a.stage.zero (by unfold finish visit at *;dsimp [k];omega) (by dsimp [k];omega),
    decide_eq_true (by dsimp [k];omega)]

theorem space (a : Pass p s m y prev z) (e : i+j≤y/13) :
    room (run z (date p m y i)) (edge p+↑(date p m y i)) prev.isSome (phase y) i j=
      decide (i+j<y/13) := by
  cases prev with
  | none => exact boundary a e
  | some v =>
    simp only [room,Option.isSome_some,if_true]
    by_cases b : i+j<y/13
    · rw [decide_eq_true b,decide_eq_true (clear a b)]
    rw [decide_eq_false b]
    apply decide_eq_false
    intro h
    have f := h v
    rw [boundary a e,decide_eq_false b] at f
    contradiction

theorem value (a : Pass p s m y prev z) (e : i+j≤y/13) :
    openCell (run z (date p m y i)) (edge p+↑(date p m y i)) prev.isSome (phase y) i j=
      decide (j<y/13-i) := by
  rw [openCell,writeRead a e,space a e,Bool.true_and,decide_eq_decide]
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
