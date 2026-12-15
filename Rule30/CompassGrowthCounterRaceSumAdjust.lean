import Rule30.CompassGrowthCounterRaceSumMachine

/-!
A completed transfer has exactly the old count in Y. The last
X remainder and the previous Y residue select a real correction
to that count. A borrow never encounters an empty register.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
variable {y i : Nat}

theorem give_step (p y i : Nat) :
    Two.step (program p) (give p y i)=back p y (i+1) := by
  simp [Two.step,program,give,back,next]

theorem back_step (p : Nat) (b : i≤y/13) :
    Two.step (program p) (back p y i)=
      if i=y/13 then (if i=0 then bonus p else tune p y 0) else give p y i := by
  by_cases h : i=0
  · subst i
    simp only [Two.step,back,program,if_pos rfl,decide_eq_true_eq]
    by_cases g : y/13=0
    · simp [g,bonus]
    simp [g,Ne.symm g,give]
  simp only [Two.step,back,program,if_neg h]
  by_cases l : i=y/13
  · subst i
    simp [tune,width,borrow,effect]
  rw [if_neg (by omega),if_neg l,give,Nat.sub_sub]

theorem width_le (y : Nat) : width y≤12 := by
  unfold width count overflow
  split <;> omega

theorem sufficient (b : i<width y) (h : borrow y=true) :
    0<effect (phase y) (y/13) i := by
  dsimp [borrow,sign,width,count,effect,overflow,phase] at *
  rw [decide_eq_true_eq] at h
  split <;> split at b <;> omega

theorem final (p y : Nat) : tune p y (width y)=drain p (rebuild y) 0 := by
  by_cases g : overflow (phase y) (phase (y/13)) <;>
    simp [tune,adjustPC,drain,effect,width,count,rebuild,adjust,g]

theorem instruction (p : Nat) (b : i<width y) :
    program p (tune p y i).pc=
      if borrow y then .decY (adjustPC (borrow y) (width y-(i+1))) .stop
      else .incY (adjustPC (borrow y) (width y-(i+1))) := by
  have h := width_le y
  have f : (idx 12 (width y-i-1)).val=width y-(i+1) := by
    change min _ _=_
    omega
  rw [tune,adjustPC,if_neg (by omega),program,f]

theorem tune_step (p : Nat) (b : i<width y) :
    Two.step (program p) (tune p y i)=tune p y (i+1) := by
  rw [Two.step,instruction p b]
  cases h : borrow y
  · have l : ¬overflow (phase y) (phase (y/13)) := by
      simpa only [borrow,sign,decide_eq_false_iff_not] using h
    simp [tune,effect,l,h,Nat.add_assoc]
  have u : overflow (phase y) (phase (y/13)) := by
    simpa only [borrow,sign,decide_eq_true_eq] using h
  have f := sufficient b h
  simp [effect,u] at f
  simp [tune,effect,u,h,Nat.sub_sub,Nat.ne_of_gt f]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
