import Rule30.CompassGrowthCounterRatesEdit

/-!
At every individual tick, including the last one, flipping just
the selector reverses the stationary answer. Arbitrary instruction
cuts assert physical sensitivity. At complete transfer boundaries
the stronger same-register restart theorem also holds.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
open Stop (detector)

theorem Path.negate {s d : State} {ps : List Pins} (h : Path s ps d) (v : Bool) :
    eval ps (!v)= !(eval ps v) := by
  induction h generalizing v with
  | done => rfl
  | @tick s d p ps _ r _ _ ih =>
    have a : p.apply (!v)= !(p.apply v) := by
      rw [r]
      cases v <;> cases flag s <;> rfl
    rw [eval,eval,a,ih]

def reversed (z : Row) (j : Int) := Growth.replace z j (!(z j))

theorem Path.sensitive {s d : State} {ps : List Pins} {z : Row} {n t : Nat}
    (h : Path s ps d) (a : Ready z n ps) (f : 8*ps.length≤n) (l : t≤ps.length) :
    detector.eventually (reversed (run z t) (point n ps-↑t)) ↔ ¬detector.eventually z := by
  induction h generalizing t z with
  | done =>
    have e : t=0 := by simpa using l
    rw [e,Int.natCast_zero,Int.sub_zero]
    have r := (a.intervene f (!(value z n []))).2.2
    change detector.eventually (Growth.replace z _ (!(value z n []))) ↔ _
    rw [r,a.event f]
    cases value z n [] <;> decide
  | @tick s d p ps u r w g ih =>
    rw [List.length_cons] at f
    cases t with
    | zero =>
      rw [Int.natCast_zero,Int.sub_zero]
      have e := (a.intervene (by rw [List.length_cons];omega) (!(value z n (p::ps)))).2.2
      change detector.eventually (Growth.replace z _ (!(value z n (p::ps)))) ↔ _
      rw [e,a.event (by rw [List.length_cons];omega),(Path.tick u r w g).negate]
      cases eval (p::ps) (value z n (p::ps)) <;> decide
    | succ t =>
      have c : detector.eventually (run z 1) ↔ detector.eventually z := by
        rw [a.next.event (by omega),a.event (by rw [List.length_cons];omega),a.written,eval]
      rw [Nat.add_comm t,run_add,shift,show point n ps+1-↑(1+t:Nat)=point n ps-↑t by omega,
        ←c]
      exact ih a.next (by omega) (Nat.le_of_succ_le_succ l)

theorem every (x y : Nat) (b : Bool) {t : Nat} (l : t≤count x y) :
    detector.eventually (edited x y b t (!(wire x y b t))) ↔
      ¬detector.eventually (row x y b) := by
  have a := (entire b x y).sensitive (placed _ b) (Nat.le_refl _) l
  rw [address] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
