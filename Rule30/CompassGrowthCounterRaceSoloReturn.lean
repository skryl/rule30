import Rule30.CompassGrowthCounterRaceSoloWest

/-!
After the turn, bounded waiting and the one-in-twelve
return gait produce an exact X-zero measurement.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
variable {p s m y t : Nat} {r : Option (Fin 13)} {z : Row}

def east (d t : Nat) : Head :=
  ⟨d-t/12,.home ⟨t%12,by omega⟩⟩

def returnAt (y t : Nat) : Head :=
  if t<delayAt y then
    ⟨distance y,.hold ⟨delayAt y-t,by unfold delayAt;omega⟩⟩
  else east (distance y) (t-delayAt y)

def flight (y t : Nat) :=
  if t≤crossing y then west t else returnAt y (t-crossing y)

def ending (y : Nat) := 153+286*(y/13)

theorem closer (d t : Nat) (z : Row) :
    next (east d t) z=east d (t+1) := by
  simp only [next,east,gait]
  split <;> congr 1 <;> first | omega | congr 1;apply Fin.ext;dsimp;omega

theorem advance (y t : Nat) (z : Row) :
    next (returnAt y t) z=returnAt y (t+1) := by
  unfold returnAt
  by_cases h : t+1<delayAt y
  · rw [if_pos (by omega),if_pos h]
    simp only [next,gait,if_neg (show ¬delayAt y-t≤1 by omega),
      show delayAt y-t-1=delayAt y-(t+1) by omega]
  rw [if_neg h]
  by_cases g : t<delayAt y
  · rw [if_pos g,show t+1-delayAt y=0 by omega]
    simp only [next,gait,if_pos (show delayAt y-t≤1 by omega)];rfl
  rw [if_neg g,closer,show t-delayAt y+1=t+1-delayAt y by omega]

theorem stepAt (a : Pass p s m y r z) (h : 13≤y) (t : Nat) :
    next (flight y t) (run z (launch p m+t))=flight y (t+1) := by
  unfold flight
  by_cases b : t<crossing y
  · rw [if_pos (by omega),if_pos (by omega),walk a b]
  by_cases e : t=crossing y
  · subst t
    rw [if_pos (by omega),if_neg (by omega),turn a h,
      show crossing y+1-crossing y=1 by omega,returnAt,if_pos (by unfold delayAt;omega)]
  rw [if_neg (by omega),if_neg (by omega),advance,show t-crossing y+1=t+1-crossing y by omega]

theorem track (a : Pass p s m y r z) (h : 13≤y) (t d : Nat) :
    roam (flight y t) (run z (launch p m+t)) d=flight y (t+d) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [roam,ih,←run_add,Nat.add_assoc,stepAt a h,Nat.add_assoc]

theorem exactTime (h : 13≤y) :
    crossing y+delayAt y+12*distance y=ending y := by
  unfold crossing distance delayAt ending;omega

theorem returns (h : 13≤y) (l : 9≤t) :
    here (flight y t)=decide (ending y≤t) := by
  have f := exactTime h
  have g : 0<distance y := by unfold distance;omega
  rw [here,decide_eq_decide,flight]
  split
  · dsimp [west];omega
  rw [returnAt];split
  · dsimp [distance];omega
  dsimp [east];omega

theorem ignored (y t : Nat) : arm (flight y t)=flight y t := by
  have h : (flight y t).mode≠.idle := by
    unfold flight returnAt west east
    split
    · simp
    split <;> simp
  simp [arm,h]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
