import Rule30.CompassGrowthCounterRatesChain

/-!
Every DECJZ has a raw physical test pin. On the introductory loop
the polarity is positive. On later phases it is zero. The selector
and both pins are consecutive cells on the very same row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
open Stop (detector)

variable (x y : Nat) (b : Bool)

def count := (script x y).length
def row := seed (script x y) b
def state := atTime (initial x y b)
def wire (t : Nat) := run (row x y b) t (site (count x y) t)

theorem address (i : Nat) :
    point (station (script x y)) (script x y)-↑i=site (count x y) i := by
  rw [←firstSite,(geometry _).1]
  rfl

theorem control {i : Nat} (a : i≤count x y) :
    wire x y b i=label (state x y b i) := by
  rw [wire,←address]
  exact (entire b x y).project (placed _ _) (loaded _ _) a

theorem physical {i : Nat} (a : i<count x y) :
    let z := run (row x y b) i
    let j := site (count x y) i
    let s := state x y b i
    z (j-2)=flag s ∧ z (j-1)=false ∧ z j=label s ∧ step z (j-1)=label (next s) := by
  rw [←address]
  exact (entire b x y).physical (placed _ _) (loaded _ _) a

theorem fires : detector.eventually (row x y b) ↔ answer x y b=false := by
  rw [row,launch,computed]

theorem deadline (h : answer x y b=false) :
    let t := 209*count x y+26
    detector.fires (run (row x y b) t) ∧ ∀ i<t, ¬detector.fires (run (row x y b) i) :=
  timing _ _ ((computed b x y).trans h)

theorem equivalent : wins (initial x y b) ↔ detector.eventually (row x y b) :=
  (outcome b x y).trans (fires x y b).symm

theorem atEnd : state x y b (count x y)=final (answer x y b) 0 := (entire b x y).reaches

theorem before {i : Nat} (g : ¬stops (state x y b i)) (a : answer x y b=false) :
    i<count x y := by
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  apply g
  rw [state,split,count,(entire b x y).reaches,final_fixed]
  exact (final_stop _ _).mpr a

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
