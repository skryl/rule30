import Rule30.CompassGrowthCounterRaceSumAlarm

/-!
Independent arithmetic description of the halting language.
Read the base-13 digits least significant first. A report occurs
on the first selected partial sum, reduced modulo thirteen.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum

def Selected (s q : Nat) : Prop :=
  if h : q=0 then hit (phase s)=true
  else hit (phase s)=true ∨ Selected (s+q%13) (q/13)
termination_by q
decreasing_by omega

def reports (y : Nat) := Selected (y%13) (y/13)

theorem sum_eq {n s : Nat} (h : n%13=(2+s)%13) (q : Nat) :
    Hot n q ↔ Selected s q := by
  induction q using Nat.strongRecOn generalizing n s with
  | ind q ih =>
    have e : send (phase n)=hit (phase s) := by
      rw [show phase n=phase (2+s) by exact Fin.ext h]
      exact flag (begin_at 0).1 s
    rw [Hot,Selected]
    split
    · rw [e]
    rw [e,ih (q/13) (by omega) (s:=s+q%13) (by unfold jump;omega)]

theorem criterion (p x y : Nat) :
    Stop.detector.eventually ((Cascade.code p plan).row (Growth.input x y)) ↔
      x≠p ∨ reports y := by
  rw [behavior,reports,sum_eq (s:=y%13) (by omega : (2+y)%13=(2+y%13)%13)]

theorem machineCriterion (p x y : Nat) :
    Halts (Two.step (program p)) (Two.stopped (program p)) (test p 0 x y) ↔
      x≠p ∨ reports y :=
  (realizes p x y).trans (criterion p x y)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
