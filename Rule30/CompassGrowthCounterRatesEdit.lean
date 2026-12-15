import Rule30.CompassGrowthCounterRatesMeasure

/-!
At each transfer start change only the selector. The next arm
uses the actual alternative payment rate, and the entire suffix,
including its stationary verdict, is still valid.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
open Stop (detector)

def edited (x y : Nat) (b : Bool) (t : Nat) (v : Bool) :=
  Growth.replace (run (row x y b) t) (site (count x y) t) v

namespace Visit
variable {x y n : Nat} {ps : List Pins} (r : Visit x y ps n) (b v : Bool)
include r

theorem position :
    point (station (script x y)) (chain n)=site (count x y) ps.length := by
  rw [←address,r.cut,point,point,List.length_append]
  omega

theorem suffix :
    Ready (run (row x y b) ps.length) (station (script x y)) (chain n) := by
  rw [row,r.cut]
  exact (Ready.split ps (placed (ps++chain n) b)).1

theorem changed :
    let z := edited x y b ps.length v
    Ready z (station (script x y)) (chain n) ∧
      value z (station (script x y)) (chain n)=v := by
  have e := (r.suffix b).replace v
  rw [r.position] at e
  exact ⟨e,by simp [value,r.position,edited,Growth.replace]⟩

theorem alarm :
    detector.eventually (edited x y b ps.length v) ↔ (v ^^ parity n)=false := by
  have f := (rounds v n).result.trans (final_label _ _)
  change eval (chain n) v=(v ^^ parity n) at f
  have d : 8*(chain n).length≤station (script x y) := by
    rw [station,r.cut,List.length_append];omega
  rw [(r.changed b v).1.event d,(r.changed b v).2,f]

theorem restart :
    let j := site (count x y) ps.length
    let z := edited x y b ps.length v
    let c := {state x y b ps.length with pc := go .send v}
    (∀ i,i≠j → z i=run (row x y b) ps.length i) ∧ (wins c ↔ detector.eventually z) := by
  refine ⟨fun _ e => if_neg e,?_⟩
  dsimp only
  rw [r.arrived,r.alarm]
  exact (rounds v n).decides

theorem reversed :
    detector.eventually (edited x y b ps.length (!(wire x y b ps.length))) ↔
      ¬detector.eventually (row x y b) := by
  rw [r.alarm,fires,r.result,r.selected]
  cases eval ps b <;> cases parity n <;> decide

theorem rescheduled (a : wins (start n v)) :
    let z := edited x y b ps.length v
    let d := 209*count x y+26-ps.length
    detector.fires (run z d) ∧ ∀ i<d, ¬detector.fires (run z i) := by
  have d : 8*(chain n).length≤station (script x y) := by
    rw [station,r.cut,List.length_append];omega
  have h := (r.alarm b v).mpr ((rounds v n).decides.mp a)
  have f := (r.changed b v).1
  have u := f.first d ((f.event d).mp h)
  rw [arrival,Stop.alarm,station,
    show (chain n).length+26*(8*(script x y).length+1)=209*count x y+26-ps.length by
      rw [count,r.cut,List.length_append];omega] at u
  exact u

theorem future {i : Nat} (a : i<(chain n).length) :
    let z := run (edited x y b ps.length v) i
    let j := site (count x y) (ps.length+i)
    let s := atTime (start n v) i
    z (j-2)=flag s ∧ z (j-1)=false ∧ z j=label s ∧ step z (j-1)=label (next s) := by
  obtain ⟨f,g⟩ := r.changed b v
  have u := (rounds v n).physical f g a
  rw [r.position,show site (count x y) ps.length-↑i=site (count x y) (ps.length+i)
    by unfold site;omega] at u
  exact u

end Visit
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
