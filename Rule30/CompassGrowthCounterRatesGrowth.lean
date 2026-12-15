import Rule30.CompassGrowthCounterRatesObserver

/-!
The rates alternate without a prescribed final date. One out-and-back
round multiplies the input by three. The two zero tests both occur
on this same orbit for every round.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon

abbrev after := iterateSource Task.onward

theorem joined (s : Task) (i j : Nat) : after s (i+j)=after (after s i) j := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add,after,iterateSource];exact ih s.onward

def Task.empty (s : Task) := Task.mk ⟨s.back,s.fast,.test⟩ 0 s.mass

theorem Task.same (s : Task) (l : s.remaining≠0) :
    (s.ordinary s.fast).empty=s.empty := by
  rw [empty,empty,s.saved l,ordinary]
  split <;> rfl

theorem Task.reaches (s : Task) : after s s.remaining=s.empty := by
  generalize h : s.remaining=k
  induction k generalizing s with
  | zero =>
    obtain ⟨a,g⟩ := s.done.mp h
    cases s with
    | mk c x y =>
      cases c with
      | mk d b p =>
        dsimp only at a g
        subst x p
        simp [after,iterateSource,empty,mass,Pay.due]
  | succ k ih =>
    have f : s.remaining≠0 := by omega
    have u := s.lower f
    rw [after,iterateSource,onward,if_neg f]
    exact (ih (s.ordinary s.fast) (by omega)).trans (s.same f)

theorem Task.crosses (s : Task) :
    after s (s.remaining+1)=start (!s.back) (!s.fast) s.mass := by
  rw [joined,s.reaches]
  change s.empty.onward=_
  have a : s.empty.remaining=0 := by simp [empty,remaining,Pay.due]
  rw [onward,if_pos a];rfl

def small (m : Nat) := Task.start false false m
def large (m : Nat) := Task.start true true m
def returnAt (m : Nat) := Task.mk ⟨true,true,.test⟩ 0 (3*m)
def amount (m i : Nat) := 3^i*m

def index (m : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => index m i+(2*amount m i+1)+(4*amount m i+1)

def signal (m i : Nat) := index m i+(2*amount m i+1)+4*amount m i

theorem outwards (m : Nat) : after (small m) (2*m+1)=large m := by
  have a := (small m).crosses
  simpa [small,large,Task.start,Task.remaining,Task.mass,rate,Pay.due] using a

theorem inwards (m : Nat) : after (large m) (4*m+1)=small (3*m) := (large m).crosses

theorem turn (m : Nat) : after (large m) (4*m)=returnAt m := by
  simpa [large,returnAt,Task.start,Task.remaining,Task.mass,Task.empty,rate,Pay.due]
    using (large m).reaches

theorem rounds (m i : Nat) : after (small m) (index m i)=small (amount m i) := by
  induction i with
  | zero => simp [index,after,iterateSource,amount]
  | succ i ih =>
    rw [index,joined,joined (small m),ih,outwards,inwards]
    rw [show amount m (i+1)=3*amount m i by
      rw [amount,amount,Nat.pow_succ,Nat.mul_comm (3^i),Nat.mul_assoc]]

theorem rearmed (m i : Nat) : after (small m) (signal m i)=returnAt (amount m i) := by
  rw [signal,joined,joined,rounds,outwards,turn]

theorem unbounded (m i : Nat) : i≤signal m i := by
  have q : i≤index m i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => rw [index];omega
  unfold signal
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon
