import Rule30.ComplexityAlarm
import Rule30.ComplexityParityAddress
import Rule30.ComplexityRouteFunctional

/-!
The final fixed instruction in both product compilers recognizes
the selected permutation by ending at state two. Dropping it turns
the same computation into a physical occurrence test. In particular
an even path count or an unreachable target is silent for all time.
-/
namespace Rule30.Complexity.Uniform
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
open Rotor.Cap (detector)
set_option maxHeartbeats 5000000
set_option maxRecDepth 9500
set_option Elab.async false
variable {α : Type} {n : Nat}

namespace Parity

theorem Program.alarms (p : Program α) (v : α → Bool) :
    detector.eventually (Alarm.row (p.pins 0) v) ↔ p.value v=true := by
  rw [Alarm.occurs,p.sound]
  cases p.value v <;> decide +kernel

theorem rings (v : α → Bool) (a : Link n → Pin α) (d t : Nat) (x z : Fin n) :
    detector.eventually (Alarm.row ((product a d t x z).pins 0) v) ↔
      ways (load v ∘ a) d t x z % 2=1 := by
  rw [Program.alarms,result,low,decide_eq_true_eq]

end Parity

namespace Route

theorem detects (v : α → Bool) (a : Edges α n) (f : Next n) (h : Graph v a f)
    (d t : Nat) (x z : Fin n) :
    detector.eventually (Alarm.row (product a d t x z 0) v) ↔ go f d t x=some z := by
  rw [Alarm.occurs,apply v a f h]
  suffices u : ∀b : Bool,flip 0 b 2≠2 ↔ b=true by rw [u,decide_eq_true_eq]
  decide +kernel

theorem reachable (g : Arc n → Bool) (h : Deterministic g) (d : Nat) (l : n≤2^d) (x z : Fin n) :
    detector.eventually (Alarm.row (product (pins z) d 0 x z 0) g) ↔ Reach.Path g x z := by
  obtain ⟨b,a⟩ := function g h
  rw [detects _ _ _ (supplied g b z a),position,reached g b z a]
  constructor
  · rintro ⟨p,w,_⟩;exact ⟨p,w⟩
  intro e
  obtain ⟨p,w,k⟩ := Reach.bounded.mp e
  exact ⟨p,w,Nat.le_trans k l⟩

end Route
end Rule30.Complexity.Uniform
