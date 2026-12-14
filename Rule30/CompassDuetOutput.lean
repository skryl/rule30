import Rule30.CompassDuetRelay

/-!
The last write before a comparison sets Gray record one.
Its literal displayed output and the next decision share ray −18.
The retained header bit selects whether that output is tested
directly or together with the current first record.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Ruler (frame)
open Gray (index)

theorem prior (k : Nat) : 1=index (8*k+1) := by
  rw [show 8*k+1=2*(2*(2*k))+1 by omega,Chime.high,Chime.low]

theorem output (b : Bool) {k : Nat} (g : k.testBit 0=false) :
    let q := device b
    let y := q.row (8*k+1)
    q.sample 1 1<118784 ∧ q.last 1=133120 ∧
      frame y 118784 (-18)=true ∧ frame y 133120=q.row (8*k+2) ∧
      (∀ t, event y t=decide (t=133120)) := by
  let q := device b
  have e : q.tap 2= -18 := line b
  have a : 29*q.pulse 1=118784 := by
    rw [Chime.Panel.pulse,spacing]
  have f : q.last 1=133120 := by
    rw [Sweep.Panel.last,spacing,Chime.fast]
  have v : q.peer (q.row (8*k+1)) 1=false := by
    rw [q.operand (prior k),Gray.record,second _ _ (by decide)]
    have z : (8*k+1).testBit 3=(k.testBit 0) := by
      rw [show 3=3+0 by decide,←Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow,
        show (8*k+1)/2^3=k by change (8*k+1)/8=k;omega]
    rw [z]
    rw [g];rfl
  have h : q.span (8*k+1) (8*k+2)=q.last 1 := by
    rw [←Radix.finish (prior k)]
    exact q.outside (prior k)
  refine ⟨by rw [←a];exact (q.atEnd _).1,f,?_,?_,?_⟩
  · change frame (q.row (8*k+1)) _ _=_
    rw [←a,←e,q.late,q.tentative (prior k),Gray.record,Sweep.zero (prior k),
      second _ _ (by decide)]
    rfl
  · rw [←f,←h];exact q.continuous (Nat.le_of_lt (Chime.rising _))
  intro t
  rw [event,detected,Panel.event,Panel.observed _ ((device b).stop (prior k))]
  have u : q.probe (q.row (8*k+1)) 1=false := by
    rw [Panel.probe,if_neg (by decide),Radix.Panel.go,v,Radix.withinBlock (by decide)]
    rfl
  change (device b).probe _ _=_ at u
  change (device b).last _=_ at f
  rw [u,if_neg (by decide),f]
  split <;> simp_all

end Rule30.Rotor.Front.Pair.Compass.Duet
