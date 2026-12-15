import Rule30.CompassGrowthCounterRaceSoloReturn

/-!
The physical trajectory is observed only at instruction
marks. These equalities connect its one-bit readout to the
earlier quotient receiver on every positive and zero debit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
variable {p s m y i : Nat} {r : Option (Fin 13)} {z : Row}

def drainAt (y i : Nat) := if i<13 then dock else flight y (11*i-133)
def writeAt (y i : Nat) := if i<13 then dock else flight y (11*i-132)
def readAt (y i : Nat) :=
  if y/13=0 then dock else flight y (153+143*(y/13)+143*i)
def giveAt (y i : Nat) := flight y (153+143*(y/13)+143*i+1)

theorem ordinary (a : Pass p s m y r z) (b : i<y) (h : (i+1)%13≠0) :
    roam (drainAt y i) (run z (visit p (m+i))) 11=drainAt y (i+1) := by
  by_cases l : i<13
  · rw [drainAt,if_pos l,idle,drainAt,if_pos (by omega)]
  rw [drainAt,if_neg l,show visit p (m+i)=launch p m+(11*i-133) by unfold launch visit;omega,
    track a (by omega),drainAt,if_neg (by omega),show 11*i-133+11=11*(i+1)-133 by omega]

theorem writing (a : Pass p s m y r z) (b : i<y) :
    roam (drainAt y i) (run z (visit p (m+i))) 1=writeAt y i := by
  unfold drainAt writeAt
  split
  · exact idle ..
  rw [show visit p (m+i)=launch p m+(11*i-133) by unfold launch visit;omega,
    track a (by omega),show 11*i-133+1=11*i-132 by omega]

theorem credit (a : Pass p s m y r z) (b : i<y) (h : (i+1)%13=0) :
    roam (arm (writeAt y i)) (run z (visit p (m+i)+1)) 10=drainAt y (i+1) := by
  by_cases l : i<13
  · have f : arm dock=flight y 0 := by rw [flight,if_pos (Nat.zero_le _),armed]
    rw [writeAt,if_pos l,f,show visit p (m+i)+1=launch p m+0 by unfold launch visit;omega,
      track a (by omega),drainAt,if_neg (by omega),show 11*(i+1)-133=10 by omega]
  rw [writeAt,if_neg l,ignored,show visit p (m+i)+1=launch p m+(11*i-132) by
      unfold launch visit;omega,
    track a (by omega),drainAt,if_neg (by omega),show 11*i-132+10=11*(i+1)-133 by omega]

theorem ready (a : Pass p s m y r z) :
    roam (drainAt y y) (run z (visit p (m+y))) (11*(26-y%13))=readAt y 0 := by
  rw [readAt,drainAt]
  by_cases h : y<13
  · rw [if_pos h,idle,if_pos (by omega)]
  rw [if_neg h,show visit p (m+y)=launch p m+(11*y-133) by unfold launch visit;omega,
    track a (by omega),if_neg (by omega),
    show 11*y-133+11*(26-y%13)=153+143*(y/13)+143*0 by omega]

theorem sees (b : i≤y/13) : here (readAt y i)=decide (i=y/13) := by
  rw [readAt]
  split
  · rw [decide_eq_true (by omega)];rfl
  rw [returns (by omega) (by omega),decide_eq_decide]
  unfold ending;omega

theorem reset (y : Nat) : clear (readAt y (y/13))=dock := by
  have f := sees (Nat.le_refl (y/13))
  rw [here,decide_eq_decide] at f
  exact if_pos (f.mpr rfl)

theorem paid (a : Pass p s m y r z) (h : i<y/13) :
    roam (readAt y i) (run z (date p m y i)) 1=giveAt y i := by
  rw [readAt,if_neg (by omega),
    show date p m y i=launch p m+(153+143*(y/13)+143*i) by unfold date launch visit refill;omega,
    track a (by omega),giveAt]

theorem giving (a : Pass p s m y r z) (h : i<y/13) :
    roam (giveAt y i) (run z (date p m y i+1)) 142=readAt y (i+1) := by
  rw [giveAt,show date p m y i+1=launch p m+(153+143*(y/13)+143*i+1) by
      unfold date launch visit refill;omega,
    track a (by omega),readAt,if_neg (by omega),
    show 153+143*(y/13)+143*i+1+142=153+143*(y/13)+143*(i+1) by omega]

theorem same (a : Pass p s m y r z) (q : hit (phase y)=false)
    (b : i≤y/13) {cap : Int} (g : edge p+↑(date p m y i)≤cap) :
    (!here (readAt y i))=debit p (run z (date p m y i)) cap := by
  rw [←Chase.same a q b g,Chase.sees b,sees b]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
