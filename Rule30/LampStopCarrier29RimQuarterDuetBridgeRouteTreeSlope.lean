import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteTreeProgram

/-! Before the requested leaf, the receiver remains sufficiently far ahead of every preceding token. -/
namespace Rule30.LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching
set_option Elab.async false

open Token

variable {n k r m t : Nat} {x : Token} {u : List Token} {b : Bool}

theorem credit (r : Nat) (b : Bool) : r*b.toNat≤r := by
  cases b <;> simp

theorem panelSpace (r : Nat) (a c : Bool) : 950+29*price (panel r a c)≤width r := by
  simp only [price,Nat.mul_add,quietCost]
  have h := credit r (gate a c)
  by_cases y : r=0
  · subst r
    cases a <;> cases c <;> decide
  unfold width boot
  omega

theorem speed (x : Token) : 29*price x+950≤length x := by
  cases x with
  | panel r a b => rw [Nat.add_comm]; exact panelSpace _ _ _
  | literal b => cases b <;> decide

theorem timeBound (u : List Token) : 29*periods u≤rays u := by
  induction u with
  | nil => decide
  | cons c u ih =>
    have d := speed c
    rw [periods,rays]
    omega

/-- Ray number m is the eastern end of the fixed comparison word. -/
def Line (n k t m : Nat) (b : Bool) (u : List Token) :=
  t+n+466+b.toNat+rays u=m+29*(k+periods u)

theorem Line.tail (h : Line n k t m b (x::u)) :
    Line (n+length x) (k+price x) t m b u := by
  unfold Line at *
  rw [periods,rays] at h
  omega

theorem Line.head (h : Line n k t m b (x::u)) :
    t+n+466+b.toNat+length x≤m+29*(k+price x) := by
  have u' := timeBound u
  rw [Line,rays,periods] at h
  omega

theorem Line.literal (h : Line n k (6+t) (n+r) b (.literal c::u)) :
    t+1545+b.toNat≤29*k+r := by
  have d := h.head
  cases c <;> simp [length,price] at d <;> omega

theorem Line.front (h : Line n k t m b (panel r a c::u)) (w : n≤m) (l : m<n+2838) :
    n+2*(t-(6+29*k))≤m := by
  have e := panelSpace r a c
  have g := h.head
  rw [length] at g
  omega

theorem Line.charge (h : Line n k t m b (panel r a c::u)) (l : m<n+width r) :
    t≤2043+29*k+344*r+29*(r*(gate a c).toNat)+144+488*compensate r ∧
    t+(n+2838)+472+137*r+55+227*compensate r≤2043+29*k+m+29*(r*(gate a c).toNat) := by
  have d := h.head
  rw [length,price,Nat.mul_add 29 k,Nat.mul_add 29 (fee r),quietCost] at d
  unfold width boot at *
  omega

end Rule30.LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching
