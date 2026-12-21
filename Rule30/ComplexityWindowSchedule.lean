import Rule30.ComplexityWindowStock
import Rule30.ComplexityAges

/-!
A schedule of individual counting fields can vary its widths, durations,
contents and preload counts. At each operation the same installation
has to be valid both at age zero and at its scheduled age, on all suffixes.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Rule30.Complexity
namespace Field.Lift.Window
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def Budget (a : Nat → Nat) (n : Nat) : Prop :=
  ∀i, i<n → ∃ (pack : Tape → Tape) (t : Tape) (w r j k d : Nat),
    a i=12*j ∧ Installed pack w r ∧ Placed pack w j k ∧ Sensor (pack t) w d ∧
    a i+d+10 ≤ a (i+1)

theorem costs {a : Nat → Nat} {n : Nat} (b : Budget a n) : Ages.Growth a n := by
  intro i l
  obtain ⟨_,_,_,_,_,_,d,e,stock,placed,sensor,cost⟩ := b i l
  apply Ages.charge (duration:=d) _ cost
  rw [e]
  exact latest stock placed sensor

theorem elapsed {a : Nat → Nat} {n m : Nat} (b : Budget a n) (l : 94*m≤n) :
    2^m*(a 0+1) ≤ a n+1 :=
  Ages.exponential (costs b) m l

end Field.Lift.Window
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
