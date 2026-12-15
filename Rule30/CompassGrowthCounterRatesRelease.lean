import Rule30.CompassGrowthCounterRatesGrowth

/-!
The recurring high-to-low return writes the same marker that can
release the fixed detector. A one-site edit there changes the next
selected rate, with the amounts intact, and starts the report.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon
open Stop (detector)

variable {n m : Nat} {y : Row}

def sampled (n : Nat) (s : Task) (z z' : Row) :=
  read n ((cursor n s).sample n z z').2

theorem VisitAt.marker (h : VisitAt n (returnAt m) y) : Marker (step y) n := by
  obtain ⟨z,t,a,e,rfl⟩ := h
  have f : t%11=9 := e
  have u := a.recurs (t:=t+1) (by omega)
  rw [run_add] at u
  exact u

theorem VisitAt.release (h : VisitAt n (returnAt m) y) :
    let c := returnAt m
    let z := step y
    let v := press z n
    z (edge n)=false ∧ v (edge n)=true ∧ (∀ j,j≠edge n → v j=z j) ∧
      sampled n c y z=Task.start false false (3*m) ∧
      sampled n c y v=Task.start false true (3*m) ∧
      ¬detector.eventually y ∧ detector.fires (run v (26*n+16)) ∧
      ∀ t<26*n+16, ¬detector.fires (run v t) := by
  have a := h.marker
  have b : press (step y) n (edge n)=true := by simp [press,Growth.replace]
  refine ⟨a.one,b,fun _ e => if_neg e,?_,?_,h.quiet,a.signal⟩
  · rw [sampled,h.response]
    exact recovered n _
  have e : test y (cursor n (returnAt m)).fast (cursor n (returnAt m)).active=true :=
    h.decided.1
  have k : out (cursor n (returnAt m)).fast (cursor n (returnAt m)).active=edge n := by
    simp [cursor,returnAt,Task.remaining,Pay.due,out,probe]
  rw [sampled,Cursor.sample,e,k,b,if_pos rfl]
  dsimp only
  rw [turned,recovered]
  rfl

theorem VisitAt.later (h : VisitAt n (small m) y) (i : Nat) :
    let t := clock n (small m) (signal m i)
    i≤t ∧ VisitAt n (returnAt (amount m i)) (run y t) ∧
      iterateSource (follow n) (cursor n (small m),y) (signal m i)=
        (cursor n (returnAt (amount m i)),run y t) := by
  obtain ⟨a,b,_⟩ := h.stream (signal m i)
  change VisitAt _ (after _ _) _ at a
  rw [rearmed] at a
  change _=(cursor _ (after _ _),_) at b
  rw [rearmed] at b
  exact ⟨Nat.le_trans (unbounded m i) (clock_lower _ _ _),a,b⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon
