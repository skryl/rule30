import Rule30.CompassGrowthCounterRaceStrideWest

/-!
The read tap for the first pair is shifted back by eleven
places. Every successful first debit still uses the site that
produces the second debit on the next ordinary Rule 30 tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride

variable {x y q i : Nat}

theorem anchor (h : x<y) (a : 0<q) (i : Nat) :
    Beacon.Marker (run (March.physical x y) (east x q i 0).t) 0 := by
  let k := (east x q i 0).t-change (3*x)
  have l : change (3*x)≤(east x q i 0).t := by dsimp [change,east,March.testX];omega
  have g := (armed (by omega : 3*x<3*y)).recurs (t:=k)
    (by dsimp [k,east,change,March.testX,shift];split <;> omega)
  rw [←run_add,show change (3*x)+k=(east x q i 0).t from Nat.add_sub_of_le l] at g
  exact g

def read (z : Row) (p : Check) :=
  frame (run z p.t) p.a (p.u+3*(8-↑(shift p.fresh)))

theorem tap (z : Row) (x q i n : Nat) :
    read z (east x q i n)=run z ((east x q i 0).t+n) (March.pin q i+↑n) := by
  unfold read
  rw [reads _ _ _ (March.pin q i+↑n-(8-↑(shift (east x q i n).fresh))) _
    (by dsimp [east,March.pin];omega),Int.sub_add_cancel]
  rw [show (east x q i n).t=(east x q i 0).t+n by dsimp [east];omega]

theorem east_one (h : x<y) (l : i<q)
    (v : Visit x y (March.eastAt q i) (east x q i 0)) :
    Visit x y (March.half q i) (east x q i 1) := by
  refine v.next (March.takeOne l) .right 1 ?_ (east_step ..) (.inl h)
  have g := tap (March.physical x y) x q i 0
  rw [Nat.add_zero,Int.natCast_zero,Int.add_zero,(March.pairs (anchor h (by omega) i) l).1] at g
  unfold read at g
  simp only [order,issue,March.eastAt,offset,route,g,if_true]
  rfl

theorem east_two (h : x<y) (l : i<q)
    (v : Visit x y (March.half q i) (east x q i 1)) :
    Visit x y (March.ex q i) (east x q i 2) := by
  refine v.next (March.takeTwo l) .right 1 ?_ (east_step ..) (.inl h)
  have g := tap (March.physical x y) x q i 1
  rw [Int.natCast_one,run,March.paidAgain (anchor h (by omega) i) l] at g
  unfold read at g
  simp only [order,issue,March.half,offset,route,g,Bool.false_eq_true,if_false]
  rfl

theorem east_three (h : x<y)
    (v : Visit x y (March.ex q i) (east x q i 2)) :
    Visit x y (March.ex2 q i) (east x q i 3) :=
  v.next (March.grantX _ _) .right 1 rfl (east_step ..) (.inl h)

theorem east_end (h : x<y)
    (v : Visit x y (March.ex2 q i) (east x q i 3)) :
    Visit x y (March.eastAt q (i+1)) (east x q (i+1) 0) := by
  refine v.next (March.grantX2 _ _) .right (283-shift (decide (i=0))) ?_ (east_last ..) (.inl h)
  have g : (east x q (i+1) 0).fresh=false := by simp [east]
  rw [g]
  rfl

theorem eastVisit (h : x<y)
    (v : Visit x y (March.eastAt q 0) (east x q 0 0)) (l : i≤q) :
    Visit x y (March.eastAt q i) (east x q i 0) := by
  induction i with
  | zero => exact v
  | succ i ih =>
    exact east_end h (east_three h (east_two h (by omega) (east_one h (by omega) (ih (by omega)))))

theorem westStart (h : x<y) (a : 0<q)
    (v : Visit x y (March.eastAt q q) (east x q q 0)) :
    Visit x y (March.westAt false q 0) (west x false q 0 0) := by
  refine v.next (March.again q) .left 11 ?_ (east_turn _ a) (.inl h)
  have g := tap (March.physical x y) x q q 0
  rw [Nat.add_zero,Int.natCast_zero,Int.add_zero,show March.pin q q=8 by unfold March.pin;omega,
    (March.endpoints (anchor h a q)).1] at g
  unfold read at g
  simp only [order,issue,March.eastAt,offset,route,g,Bool.false_eq_true,if_false]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
