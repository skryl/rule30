import Rule30.CouplerBeat

namespace Rule30.Coupler.Beat.Wake
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j p q : Int} {n t : Nat}

/-! The first disagreement with the period-80 clock, and
a slope condition isolating the remaining finite graph question. -/

def Spot (x : Row) (q i : Int) :=
  (∀j<i,x j=bit (q+j)) ∧ x i≠bit (q+i)

def Path (x : Row) (q : Int) (d : Nat → Int) :=
  ∀t,Spot (run x t) (q+10*↑t) (d t)

def Gap : Prop :=
  ∀ (x : Row) (q : Int) (d : Nat → Int), Path x q d →
    ∀l u : Int,(∀t : Nat,2*(t:Int)+l≤3*d t) → (∀t : Nat,d t≤↑t+u) → False

theorem unique (h : Spot x q i) (g : Spot x q j) : i=j := by
  by_cases b : i<j
  · exact False.elim (h.2 (g.1 _ b))
  by_cases c : j<i
  · exact False.elim (g.2 (h.1 _ c))
  omega

end Rule30.Coupler.Beat.Wake
