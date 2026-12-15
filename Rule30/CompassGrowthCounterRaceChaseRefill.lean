import Rule30.CompassGrowthCounterRaceChaseDrain

/-!
A positive debit starts the courier or lets it continue.
The arrival that witnesses a zero debit resets both walkers,
including when the transfer was empty from the start.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
variable {p s m y i : Nat} {r : Option (Fin 13)} {z : Row}

def pay (p y i : Nat) : Order p :=
  ⟨.upY (phase y) (phase i),1,if i=0 then .start else .none,0⟩

theorem payment (b : i<y/13) :
    issue (Sum.back p y i).pc 0 (readAt (y/13) i) z=pay p y i := by
  simp only [issue,Sum.back,sees (Nat.le_of_lt b),decide_eq_false (Nat.ne_of_lt b)]
  by_cases h : i=0
  · subst i;rfl
  rw [if_neg h,pay,if_neg h];rfl

theorem sent (p : Nat) (b : i<y/13) :
    arriveTeam (pay p y i) (readAt (y/13) i)=giveAt (y/13) i := by
  by_cases h : i=0 <;> simpa [arriveTeam,pay,h,applyAction] using paid b

theorem reload (a : Pass p s m y r z) (h : 0<y) (q : hit (phase y)=false)
    (b : i≤y/13) :
    Advances (Sum.back p y i) (readAt (y/13) i) 0 (run z (date p m y i)) := by
  have f := a.stage.roomFor a.stage.bound
  have l : s≤date p m y i := by unfold date visit refill;unfold visit at f;omega
  rw [Advances,back_step p b]
  by_cases g : i<y/13
  · rw [if_neg (Nat.ne_of_lt g),payment g]
    apply after a q (v:=date p m y i+1) rfl rfl l
      (by unfold date visit origin lastX delay;split <;> omega)
    rw [sent p g]
    exact .upY a h q i g
  have e : i=y/13 := by omega
  subst i
  rw [if_pos rfl]
  simp only [issue,Sum.back,sees (Nat.le_refl _),decide_eq_true rfl]
  by_cases d : y/13=0
  · simp only [if_pos d,route,if_true]
    apply after a q (v:=date p m y (y/13)+1) rfl rfl l
      (by unfold date visit origin lastX delay;split <;> omega)
    rw [run_add]
    apply At.more
    have w := a.stable d q (t:=date p m y (y/13)) (by unfold finish date visit refill;omega)
    rw [show date p m y (y/13)%11=6 by unfold date visit base;omega] at w
    exact w
  simp only [if_neg d,route,decide_true,if_true,fix,
    show count (phase y) (phase (y/13))=width y from rfl]
  by_cases u : width y=0
  · rw [if_pos u,←u,Sum.final]
    apply after a q (v:=visit p (origin m y)) rfl
      (by dsimp [date,visit,origin,lastX];omega) l (by omega)
    simp only [arriveTeam,applyAction,reset,quiet]
    exact .down (a.next (by omega) q) 0 (by omega)
  rw [if_neg u]
  apply after a q (v:=correction p m y 0) rfl
    (by dsimp [date,visit,correction,lastX];omega) l
    (by unfold correction visit origin delay;split <;> omega)
  simp only [arriveTeam,applyAction,reset,quiet]
  exact .tune a (by omega) q 0 (by omega)

theorem upY (a : Pass p s m y r z) (h : 0<y) (q : hit (phase y)=false)
    (b : i<y/13) :
    Advances (give p y i) (giveAt (y/13) i) 0 (run z (date p m y i+1)) := by
  have f := a.stage.roomFor a.stage.bound
  rw [Advances,give_step]
  simp only [give,issue,route,←Feedback.next]
  apply after a q (v:=date p m y (i+1)) rfl
    (by dsimp [date,visit,go];omega) (by unfold date visit refill;unfold visit at f;omega)
    (by unfold date visit origin lastX delay;split <;> omega)
  rw [arriveTeam,go,applyAction,giving]
  exact .reload a h q (i+1) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
