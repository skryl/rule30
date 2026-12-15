import Rule30.CompassGrowthCounterSwitch

/-!
X decreases at least once per full cycle until empty. From an
empty X onwards, no command can turn low back into high. Earlier
X tests have unrestricted control on the nonzero exit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch

variable {k : Nat} (p : Program k) (m : Money) (b : Bool)

def amount (i : Nat) := (memory (operations p) m i).x

theorem decreasing (t : Nat) : amount p m (t+1)≤amount p m t := by
  rw [amount,amount,update]
  cases h : action p (slot k t) <;> simp [operations,h,Op.act]

theorem monotone {i t : Nat} (h : i≤t) : amount p m t≤amount p m i := by
  induction t with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ t ih =>
    by_cases e : i=t+1
    · rw [e];exact Nat.le_refl _
    exact Nat.le_trans (decreasing p m t) (ih (by omega))

theorem guard (n : Nat) : action p (slot k (n*(k+1)))=.testX := by
  have a : slot k (n*(k+1))=slot k 0 := skip k n 0
  rw [a,action,if_pos (by simp [slot])]

theorem drained (n : Nat) : amount p m (n*(k+1))≤m.x-n := by
  induction n with
  | zero => rw [Nat.zero_mul];exact Nat.le_refl _
  | succ n ih =>
    have a : amount p m (n*(k+1)+1)=amount p m (n*(k+1))-1 := by
      rw [amount,amount,update,operations,guard];rfl
    have d := monotone p m (i:=n*(k+1)+1) (t:=(n+1)*(k+1)) (by rw [Nat.succ_mul];omega)
    omega

def endCycle (k : Nat) (m : Money) := bound k m*(k+1)

theorem spent {i : Nat} (h : endCycle k m≤i) : amount p m i=0 := by
  have a := drained p m (bound k m)
  have g := monotone p m h
  unfold endCycle at g
  unfold bound at *
  omega

theorem tested (t : Nat) (h : action p (slot k t)=.testX) :
    test p m t=decide (amount p m t=0) := by
  rw [flag,operations,h];rfl

theorem retention (t : Nat) (l : amount p m t=0) :
    transition p m t false=false := by
  rw [transition,route]
  by_cases a : action p (slot k t)=.testX
  · rw [tested p m t a,decide_eq_true l,a];rfl
  simp [a]

theorem released (t : Nat) (u : Bool) :
    release p m t u=true ↔
      action p (slot k t)=.testX ∧ amount p m t=0 ∧ u=false := by
  by_cases a : action p (slot k t)=.testX
  · simp [release,exit,tested p m t a,a]
  simp [release,exit,a]

theorem dark {t : Nat} (h : (state p m b t).pc=none) :
    amount p m t=0 ∧ control p m b t=false := by
  induction t with
  | zero => cases h
  | succ t ih =>
    have e : amount p m t=0 ∧ control p m b t=false := by
      rcases (failure p m b t).mp h with g|g
      · exact ih g
      exact ((released p m t _).mp g).2
    have a := decreasing p m t
    exact ⟨by omega,by rw [control,e.2,retention p m t e.1]⟩

theorem holds {i t : Nat} (a : endCycle k m≤i) (l : i≤t)
    (g : control p m b i=false) : control p m b t=false := by
  induction t with
  | zero => rw [show 0=i by omega];exact g
  | succ t ih =>
    by_cases e : i=t+1
    · rw [←e];exact g
    rw [control,ih (by omega),retention p m t (spent p m (by omega))]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch
