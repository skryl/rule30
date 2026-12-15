import Rule30.CompassGrowthCounterRaceChaseRefill

/-!
The saved delay is bounded. It bridges the last actual
correction instruction to the next drain. At each borrow
the station tests a live Y sample.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
variable {p s m y i : Nat} {r : Option (Fin 13)} {z : Row}

theorem unspent (a : Pass p s m y r z) (h : 0<y/13)
    (q : hit (phase y)=false) (b : i<width y) :
    run z (correction p m y i) 5=false := by
  have w := width_le y
  have l : finish p (m+y)≤correction p m y i := by
    unfold finish correction visit lastX refill;omega
  have u : lastX m y+1+i<origin m y := by unfold origin delay;split <;> omega
  have f := ((a.next h q).stage.ready.pins (i:=lastX m y+1+i) l (by omega)).2.1
  unfold correction at l
  rw [look,←run_add,Nat.add_sub_of_le l,decide_eq_false (by omega)] at f
  exact f

theorem tailSize (y : Nat) :
    (tail y).val=11*(delay (phase y) (phase (y/13))-width y) ∧ 1≤(tail y).val := by
  refine ⟨rfl,?_⟩
  change 1≤11*(delay _ _-width y)
  have w := width_le y
  unfold delay;split <;> omega

theorem adjust (a : Pass p s m y r z) (h : 0<y/13)
    (q : hit (phase y)=false) (b : i<width y) :
    Advances (Sum.tune p y i) dock (tail y) (run z (correction p m y i)) := by
  have f := a.stage.roomFor a.stage.bound
  have l : s≤correction p m y i := by
    unfold correction visit lastX refill;unfold visit at f;omega
  have w := width_le y
  have c : (idx 12 (width y-i-1)).val=width y-(i+1) := by
    change min _ _=_
    omega
  rw [Advances,tune_step p b]
  have g : (Sum.tune p y i).pc=.tune (borrow y) (idx 12 (width y-i-1)) := by
    rw [Sum.tune,adjustPC,if_neg (by omega)]
  simp only [g,issue,route,taps,unspent a h q b,Bool.and_false,Bool.false_eq_true,if_false,c]
  by_cases e : i+1=width y
  · rw [if_pos (by omega),e,Sum.final,Nat.max_eq_right (tailSize y).2]
    apply after a q (v:=visit p (origin m y)) rfl _ l (by omega)
    · rw [arriveTeam,go,applyAction,quiet]
      exact .down (a.next h q) 0 (by omega)
    dsimp [correction,go,visit,origin]
    rw [(tailSize y).1]
    unfold delay;split <;> omega
  rw [if_neg (by omega)]
  apply after a q (v:=correction p m y (i+1)) rfl
    (by dsimp [correction,visit];omega) l
    (by unfold correction visit origin delay;split <;> omega)
  rw [arriveTeam,applyAction,quiet]
  exact .tune a h q (i+1) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
