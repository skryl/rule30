import Rule30.DoubleTapePentPulse

/-! A tight latency bound for the abstract View contract. Here the 1118
loading bits of each pass are completely arbitrary. Actual Pent streams
may admit faster detectors if their loading words are checked. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest.Pulse
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (strip plain)

def fill (q : State) (early : Nat → Bool) (t : Nat) :=
  if t%6566<1118 then early t else strip true false q true (t%6566)

theorem valid (q : State) (early : Nat → Bool) :
    View (fill q early) (fun _ => q) := by
  intro i t l u
  rw [fill,show (6566*i+t)%6566=t by omega,if_neg (by omega)]

/-- In the next silent pass, fake the first 202 constrained samples
of a zero pass using the last 202 unconstrained samples. -/
def negative := fill 1 (fun t => strip true false 0 true (t-6364))
def positive := fill 0 (fun t => negative (6364+t))

theorem positiveView : View positive (fun _ => 0) := valid _ _
theorem negativeView : View negative (fun _ => 1) := valid _ _

private theorem matchStrip {t : Nat} (l : 1320≤t) (u : t<6034) :
    strip true false 0 true t=strip true false 1 true (t-202) := by
  by_cases e : t=6033
  · subst t;decide +kernel
  rw [strip,strip,show Beat.delay true=1118 by rfl,show Beat.period true=6566 by rfl,
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    Beat.pulse,Beat.pulse,if_neg (by omega),if_neg (by simp),plain,plain,stock,stock]
  apply bit.same
  omega

theorem matched {t : Nat} (h : t<6034) : positive t=negative (6364+t) := by
  rw [positive,fill,Nat.mod_eq_of_lt (by omega)]
  split
  · rfl
  next l =>
    rw [negative,fill,show (6364+t)%6566=t-202 by omega]
    split
    · rw [Nat.add_sub_cancel_left]
    exact matchStrip (by omega) h

def window (f : Nat → Bool) (t n : Nat) := fun i : Fin n => f (t+i.val)

/-- Every segment available by tick 6033 on positive also occurs
on negative. No clock-free predicate on such a window can separate
all zero outputs from all nonzero outputs under View alone. -/
theorem lowerBound {n : Nat} (test : (Fin n → Bool) → Prop)
    (safe : ∀ f,View f (fun _ => 1) → ∀ t,¬test (window f t n))
    (t : Nat) (u : t+n≤6034) : ¬test (window positive t n) := by
  have e : window positive t n=window negative (6364+t) n := by
    funext i
    rw [window,window,matched (by omega),Nat.add_assoc]
  rw [e]
  exact safe _ negativeView _

theorem tight :
    complete positive 6034 ∧ ∀ t,¬complete negative t := by
  constructor
  · exact (positiveView.complete _).mpr ⟨0,rfl,rfl⟩
  intro t h
  obtain ⟨_,_,v⟩ := (negativeView.complete t).mp h
  exact absurd v (by decide)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest.Pulse
