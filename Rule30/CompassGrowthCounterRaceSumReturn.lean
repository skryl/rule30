import Rule30.CompassGrowthCounterRaceSumMove

/-!
On the X-zero row the machine either has no credits at all
and enters growth, or corrects the transferred Y amount. Every
borrow tests Y on its own actual positive row. The adjustment
is followed by the next drain of the written register.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum

variable {p y i s m u : Nat} {r : Option (Fin 13)} {z : Row}

theorem Pass.restart (a : Pass p s m y r z) (h : 0<y/13) (q : hit (phase y)=false)
    (l : s≤u) (b : i≤width y) (g : u<correction p m y i) :
    Move (tune p y i) (run z u) := by
  have w := width_le y
  by_cases e : i=width y
  · subst i
    rw [Sum.final]
    apply a.continue (v:=visit p (origin m y)) q l _ (by omega) (.down (a.next h q) 0 (by omega))
    unfold correction visit at g
    unfold visit origin delay;split <;> omega
  exact a.continue q l g (by unfold correction visit origin delay;split <;> omega)
    (.tune a h q i (by omega))

theorem backStep (a : Pass p s m y r z) (h : 0<y) (q : hit (phase y)=false)
    (b : i≤y/13) :
    Move (Two.step (program p) (back p y i)) (run z (date p m y i)) := by
  have f := a.stage.roomFor a.stage.bound
  have l : s≤date p m y i := by unfold date visit refill;unfold visit at f;omega
  rw [direct a q b (Int.le_refl _),route,readDebit a q b (Int.le_refl _)]
  by_cases g : i<y/13
  · rw [decide_eq_true g,if_pos rfl]
    exact a.continue (v:=date p m y i+1) q l (by omega)
      (by unfold date visit origin lastX delay;split <;> omega)
      (.upY a h q i g)
  rw [decide_eq_false g,if_neg (by decide)]
  by_cases e : i=0
  · subst i
    rw [if_pos rfl]
    apply a.continue (v:=date p m y 0+1) q l (by omega)
      (by unfold date visit origin lastX delay;split <;> omega)
    rw [run_add]
    apply Rel.more
    have w := a.stable (by omega) q (t:=date p m y 0) (by unfold finish date visit refill;omega)
    rw [show date p m y 0%11=6 by unfold date visit base;omega] at w
    exact w
  rw [if_neg e]
  exact a.restart (by omega) q l (by omega) (by unfold date correction visit lastX;omega)

theorem giveStep (a : Pass p s m y r z) (h : 0<y) (q : hit (phase y)=false)
    (b : i<y/13) :
    Move (Two.step (program p) (give p y i)) (run z (date p m y i+1)) := by
  have f := a.stage.roomFor a.stage.bound
  rw [give_step]
  exact a.continue (v:=date p m y (i+1)) q (by unfold date visit refill;unfold visit at f;omega)
    (by unfold date visit;omega) (by unfold date visit origin lastX delay;split <;> omega)
    (.reload a h q (i+1) (by omega))

def fromTune (p y i : Nat) (w : Row) :=
  if borrow y && zero w then done p 0 (effect (phase y) (y/13) i) else tune p y (i+1)

theorem correctRead (a : Pass p s m y r z) (q : hit (phase y)=false) (b : i<width y) :
    zero (run z (correction p m y i))=false := by
  have w := width_le y
  have f := a.later q (i:=lastX m y+1+i) (by unfold lastX refill;omega)
    (by unfold origin delay;split <;> omega)
  rw [run] at f
  rw [correction,zero,f];rfl

theorem fromBorrow (a : Pass p s m y r z) (q : hit (phase y)=false) (b : i<width y) :
    Two.step (program p) (tune p y i)=fromTune p y i (run z (correction p m y i)) := by
  rw [tune_step p b,fromTune,correctRead a q b,Bool.and_false,if_neg (by decide)]

theorem tuneStep (a : Pass p s m y r z) (h : 0<y/13) (q : hit (phase y)=false)
    (b : i<width y) :
    Move (Two.step (program p) (tune p y i)) (run z (correction p m y i)) := by
  have f := a.stage.roomFor a.stage.bound
  rw [fromBorrow a q b,fromTune,correctRead a q b,Bool.and_false,if_neg (by decide)]
  exact a.restart h q (by unfold correction visit lastX refill;unfold visit at f;omega)
    (by omega) (by unfold correction visit;omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
