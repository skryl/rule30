import Rule30.QueueDialMarksFixed

/-! No passive predicate of a comoving suffix suffices on these
very same compiled instances. The initialized marks distinguish a
run from a later suffix of another run. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
open Pulse (Word)
open Ruler (frame)
local notation "ray" => Kite.depth
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def future (x : Row) (s : Nat) := fun t => frame x (s+t)

theorem aligned (n : Nat) : field n 0=base n := by
  funext i;rw [field,Anchor.move,Int.sub_zero]

theorem suffix {m n : Nat} (h : m≤n) (t : Nat) :
    future (field n 0) t=future (field m 0) (2^n-2^m+t) := by
  funext u
  have g := Nat.pow_le_pow_right (by decide : 0<2) h
  simp only [future,aligned,base,←Ruler.add]
  exact congrArg (frame Pin.single) (by omega)

theorem larger (p : Two.CM.Table) (q x y : Nat) :
    input p ⟨q,x,y⟩ ≤ input p ⟨q,x+1,y⟩ := by
  simp only [input,DoubleRelay.Bobbin.Universal.number,Two.CM.start,
    DoubleRelay.Bobbin.Universal.X]
  omega

theorem opposed :
    alarm (field (input Two.CM.example3 ⟨0,1,0⟩) 0) ∧
    ¬alarm (field (input Two.CM.example3 ⟨0,0,0⟩) 0) := by
  rw [fixed,fixed,Two.CM.example3_result,Two.CM.example3_result];omega

theorem passive :
    ¬∃test : (Nat → Row) → Prop,∀p s,
      (∃t,test (future (field (input p s) 0) t)) ↔ alarm (field (input p s) 0) := by
  rintro ⟨test,g⟩
  obtain ⟨t,h⟩ := (g Two.CM.example3 ⟨0,1,0⟩).mpr opposed.1
  rw [suffix (larger Two.CM.example3 0 0 0)] at h
  exact opposed.2 ((g Two.CM.example3 ⟨0,0,0⟩).mp ⟨_,h⟩)

theorem anywhere :
    ¬∃test : Row → Prop,∀p s,
      (∃t,test (frame (field (input p s) 0) t)) ↔ Two.CM.Terminates p s := by
  rintro ⟨test,g⟩
  apply passive
  refine ⟨fun r => test (r 0),fun p s => ?_⟩
  simp only [future,Nat.add_zero,fixed]
  exact g p s

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
