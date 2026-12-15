import Rule30.CompassGrowthCounterRaceChaseMeet

/-!
The first INC X write arrives at tick 133 of a Y pass.
At that tick the scout is armed for a 153-tick delay. Repeated
credits do not restart it. The first X debit releases the courier.
The station can test the register at each subsequent debit by
checking only for the scout's presence at position zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase

def drainAt (i : Nat) := if i<13 then dock else outbound (11*i-133)
def writeAt (i : Nat) := if i<13 then dock else outbound (11*i-132)
def readAt (q i : Nat) :=
  if i=0 then (if q=0 then dock else outbound (153+143*q))
  else orbit q (143*i)
def giveAt (q i : Nat) := orbit q (143*i+1)

variable {i q : Nat}

theorem ordinary (h : (i+1)%13≠0) : runWalk (drainAt i) 11=drainAt (i+1) := by
  by_cases b : i<13
  · rw [drainAt,if_pos b,quiet,drainAt,if_pos (by omega)]
  rw [drainAt,if_neg b,more,drainAt,if_neg (by omega),show 11*i-133+11=11*(i+1)-133 by omega]

theorem writing (i : Nat) : runWalk (drainAt i) 1=writeAt i := by
  unfold drainAt writeAt
  split
  · exact quiet _
  rw [more,show 11*i-133+1=11*i-132 by omega]

theorem credit (h : (i+1)%13=0) : runWalk (arm (writeAt i)) 10=drainAt (i+1) := by
  by_cases b : i<13
  · rw [writeAt,if_pos b,timed,drainAt,if_neg (by omega),show 11*(i+1)-133=10 by omega]
  rw [writeAt,if_neg b,ignored,more,drainAt,if_neg (by omega),
    show 11*i-132+10=11*(i+1)-133 by omega]

theorem ready (y : Nat) : runWalk (drainAt y) (11*(26-y%13))=readAt (y/13) 0 := by
  rw [readAt,if_pos rfl,drainAt]
  by_cases b : y<13
  · rw [if_pos b,quiet,if_pos (by omega)]
  rw [if_neg b,more,if_neg (by omega),show 11*y-133+11*(26-y%13)=153+143*(y/13) by omega]

theorem sees (b : i≤q) : arrived (readAt q i)=decide (i=q) := by
  by_cases h : i=0
  · subst i
    rw [readAt,if_pos rfl]
    by_cases e : q=0
    · subst q;rfl
    rw [if_neg e,arrived,outbound,if_neg (by omega)]
    dsimp [scout,ceil16];rw [decide_eq_decide];omega
  rw [readAt,if_neg h,observes,decide_eq_decide]
  omega

theorem reset (q : Nat) : clear (readAt q q)=dock := by
  by_cases e : q=0
  · subst q;rfl
  rw [readAt,if_neg e,docked]

theorem paid (h : i<q) :
    runWalk (if i=0 then launch (readAt q i) else readAt q i) 1=giveAt q i := by
  by_cases b : i=0
  · subst i
    rw [if_pos rfl,readAt,if_pos rfl,if_neg (by omega),release,chase]
    rfl
  rw [if_neg b,readAt,if_neg b,stride,giveAt]

theorem giving (q i : Nat) : runWalk (giveAt q i) 142=readAt q (i+1) := by
  rw [giveAt,stride,readAt,if_neg (by omega),show 143*i+1+142=143*(i+1) by omega]

theorem same {p s m y i : Nat} {r : Option (Fin 13)} {z : Row}
    (a : Pass p s m y r z) (q : hit (phase y)=false)
    (b : i≤y/13) {cap : Int} (g : edge p+↑(date p m y i)≤cap) :
    (!arrived (readAt (y/13) i))=debit p (run z (date p m y i)) cap := by
  rw [sees b,readDebit a q b g]
  by_cases h : i=y/13
  · simp [h]
  rw [decide_eq_false h,decide_eq_true (by omega)];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
