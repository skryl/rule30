import Rule30.CompassGrowthCounterRaceSoloHead

/-!
The first disagreement is detected without a distance test.
At the crossing the finite phase alone supplies the correction
needed for the return trip.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
variable {p s m y t : Nat} {r : Option (Fin 13)} {z : Row}

def launch (p m : Nat) := visit p m+133
def distance (y : Nat) := y-12
def crossing (y : Nat) := 10*distance y-1
def delayAt (y : Nat) := 418-22*(y%13)
def west (t : Nat) : Head :=
  ⟨(t+1)/10,.scan (dial ((t+1)/10)) ⟨(t+1)%10,by omega⟩⟩

theorem armed : arm dock=west 0 := rfl

theorem stride (t : Nat) :
    seek ((t+1)/10) (dial ((t+1)/10)) ⟨(t+1)%10,by omega⟩=west (t+1) := by
  simp only [seek,west]
  split
  · have a : dial ((dial ((t+1)/10)).val+1)=dial ((t+1+1)/10) := by
      apply Fin.ext;dsimp [dial];omega
    rw [a,show (t+1)/10+1=(t+1+1)/10 by omega]
    congr 2
    apply Fin.ext;dsimp;omega
  rw [show (t+1+1)/10=(t+1)/10 by omega]
  congr 2
  apply Fin.ext;dsimp;omega

theorem walk (a : Pass p s m y r z) (b : t<crossing y) :
    next (west t) (run z (launch p m+t))=west (t+1) := by
  have g : ¬((t+1)%10=0 ∧
      changed (dial ((t+1)/10)) (run z (launch p m+t) (site ((t+1)/10)))=true) := by
    rintro ⟨l,h⟩
    unfold crossing distance at b
    rw [show launch p m+t=sampleTime p m ((t+1)/10) by unfold launch sampleTime;omega,
      seen a (by omega),decide_eq_true_eq] at h
    omega
  simp only [next,west,gait,if_neg g]
  exact stride t

theorem captured (a : Pass p s m y r z) (h : 13≤y) :
    changed (dial (distance y))
      (run z (launch p m+crossing y) (site (distance y)))=true := by
  rw [show launch p m+crossing y=sampleTime p m (distance y) by
    unfold launch crossing distance sampleTime;omega,seen a (by unfold distance;omega),
    decide_eq_true (by unfold distance;omega)]

theorem whereAt (h : 13≤y) :
    west (crossing y)=⟨distance y,.scan (dial (distance y)) 0⟩ := by
  rw [west,show (crossing y+1)/10=distance y by unfold crossing distance;omega]
  congr 2
  apply Fin.ext;dsimp [crossing,distance];omega

theorem amount_eq (h : 13≤y) : amount (dial (distance y))=delayAt y := by
  dsimp [amount,dial,distance,delayAt];omega

theorem turn (a : Pass p s m y r z) (h : 13≤y) :
    next (west (crossing y)) (run z (launch p m+crossing y))=
      ⟨distance y,.hold ⟨delayAt y-1,by unfold delayAt;omega⟩⟩ := by
  simp only [whereAt h,next,gait,captured a h,and_self,if_true,amount_eq h]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
