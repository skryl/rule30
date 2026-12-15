import Rule30.CompassGrowthCounterRaceSoloDrain

/-!
The crossing time supplies the same X-zero bit on every
visit. No other operand is read by the station. The second
walker can be removed without rescheduling instructions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
variable {p s m y i : Nat} {r : Option (Fin 13)} {z : Row}

theorem send (a : Pass p s m y r z) (b : i<y/13) :
    arrive (Chase.pay p y i) (readAt y i) (run z (date p m y i))=giveAt y i := by
  by_cases e : i=0 <;> simpa [arrive,Chase.pay,command,e] using paid a b

theorem reload (a : Pass p s m y r z) (h : 0<y) (q : hit (phase y)=false)
    (b : i≤y/13) :
    Advances (Sum.back p y i).pc 0 (readAt y i) (Chase.readAt (y/13) i)
      (run z (date p m y i)) := by
  rw [Advances]
  by_cases g : i<y/13
  · rw [Chase.payment g]
    apply between (v:=date p m y i+1) rfl
    rw [send a g,Chase.sent p g]
    exact .upY a h q i g
  have e : i=y/13 := by omega
  subst i
  simp only [Chase.issue,Sum.back,Chase.sees (Nat.le_refl _),decide_eq_true rfl]
  by_cases d : y/13=0
  · simp only [if_pos d,Chase.route,decide_true,if_true]
    exact .more _ _ _
  simp only [if_neg d,Chase.route,decide_true,if_true,Chase.fix,
    show count (phase y) (phase (y/13))=width y from rfl]
  by_cases u : width y=0
  · rw [if_pos u]
    apply between (v:=visit p (origin m y)) (by dsimp [date,visit,origin,lastX];omega)
    simp only [arrive,command,reset,idle,Chase.arriveTeam,Chase.applyAction,Chase.reset,Chase.quiet]
    exact .down (a.next (by omega) q) 0 (by omega)
  rw [if_neg u]
  apply between (v:=correction p m y 0) (by dsimp [date,visit,correction,lastX];omega)
  simp only [arrive,command,reset,idle,Chase.arriveTeam,Chase.applyAction,Chase.reset,Chase.quiet]
  exact .tune a (by omega) q 0 (by omega)

theorem upY (a : Pass p s m y r z) (h : 0<y) (q : hit (phase y)=false)
    (b : i<y/13) :
    Advances (give p y i).pc 0 (giveAt y i) (Chase.giveAt (y/13) i)
      (run z (date p m y i+1)) := by
  simp only [Advances,give,Chase.issue,Chase.route,←Feedback.next]
  apply between (v:=date p m y (i+1)) (by dsimp [date,visit,Chase.go];omega)
  rw [arrive,Chase.arriveTeam,Chase.go,command,giving a b,Chase.applyAction,Chase.giving]
  exact .reload a h q (i+1) (by omega)

theorem adjust (a : Pass p s m y r z) (h : 0<y/13)
    (q : hit (phase y)=false) (b : i<width y) :
    Advances (Sum.tune p y i).pc (Chase.tail y) dock Chase.dock (run z (correction p m y i)) := by
  have w := width_le y
  have c : (idx 12 (width y-i-1)).val=width y-(i+1) := by
    change min _ _=_
    omega
  have g : (Sum.tune p y i).pc=.tune (borrow y) (idx 12 (width y-i-1)) := by
    rw [Sum.tune,adjustPC,if_neg (by omega)]
  simp only [Advances,g,Chase.issue,Chase.route,Chase.taps,Chase.unspent a h q b,
    Bool.and_false,Bool.false_eq_true,if_false,c]
  by_cases e : i+1=width y
  · rw [if_pos (by omega),Nat.max_eq_right (Chase.tailSize y).2]
    apply between (v:=visit p (origin m y)) _
    · rw [arrive,Chase.arriveTeam,Chase.go,command,idle,Chase.applyAction,Chase.quiet]
      exact .down (a.next h q) 0 (by omega)
    dsimp [correction,Chase.go,visit,origin]
    rw [(Chase.tailSize y).1]
    unfold delay;split <;> omega
  rw [if_neg (by omega)]
  apply between (v:=correction p m y (i+1)) (by dsimp [correction,visit];omega)
  rw [arrive,Chase.arriveTeam,command,idle,Chase.applyAction,Chase.quiet]
  exact .tune a h q (i+1) (by omega)

theorem Link.advance {pc : Label p} {e : Chase.Spare} {h : Head} {a : Chase.Pair}
    (b : Link p pc e h a z) : Advances pc e h a z := by
  cases b with
  | check x y i l f => exact compare y l f
  | down g i l => exact Solo.down g l
  | upX g i l f => exact carry g l f
  | reload g u q i l => exact Solo.reload g u q l
  | upY g u q i l => exact Solo.upY g u q l
  | tune g u q i l => exact Solo.adjust g u q l
  | stop h a w => exact .stop _ _ _
  | more h a w => exact .more _ _ _

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
