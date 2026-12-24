import Rule30.BobbinLogicTailPrimeEpochSwitchDecision

/-!
Read any two lower bits of the accumulated natural into a higher
raw toggle over a full increment. The input bits are logical digits.
The target is one site on the physical hierarchy. All other lower
logical digits have a common setting, independent of the input pair.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register
open Readout
open Ruler.Tapped.Flow (Digital)
open Arithmetic (Agree)
open Transit

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

/-- Logical bit numbering starts at zero above the two controller cells. -/
def logical : Ruler.Tapped.Flow.Bits := fun n => n.testBit

/-- At count n the controller is sampled just after its last carry. -/
def physical (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) :
    Ruler.Tapped.Flow.Bits :=
  fun n j => entry s i (Readout.base s R i p+4*n) (R (i+(j+2)))

theorem logical_digits : Digital logical := by
  intro j n
  rw [logical,logical,Nat.add_comm]
  exact Nat.testBit_two_pow_add_eq n j

variable {s : Tape} {R : Nat → Nat} {d i : Nat} {p : Chain.Signs}

theorem physical_digits (h : Tower s d R) (i : Nat) (p : Chain.Signs) :
    Digital (physical s R i p) := by
  intro j n
  rw [physical,physical,
    show Readout.base s R i p+4*(n+2^j)=Readout.base s R i p+4*n+2^(j+2) by
      rw [Nat.mul_add,Nat.pow_add];omega]
  exact (show ∀x y : Bool,x≠y → x=(!y) by decide) _ _ (h.words i (j+2) (Readout.base s R i p+4*n))

/-- The complete table for the toggle of cell m depends only on
    the m lower logical digits. Its full mixed difference is one. -/
theorem all_lower (h : Tower s d R) (i : Nat) (p : Chain.Signs) (m : Nat) :
    ∃test,Controlled.Small m test ∧ Lag.full m test (logical 0)=true ∧
      ∀n,physical s R i p (n+1) m=
        (physical s R i p n m ^^ test (logical n)) := by
  have f := physical_digits h i p
  refine ⟨Lag.lookup logical (physical s R i p) m,Lag.lookup.low _ _ _,
    Lag.lookup.odd logical_digits f _,fun n => ?_⟩
  rw [Lag.lookup.toggles logical_digits f,Capture.Relation.delta,
    ← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem high_gate (h : Tower s d R) (i : Nat) (p : Chain.Signs)
    {a b m : Nat} (lt : a<b) (hi : b<m) :
    ∃aux l r z,∀n u v,Agree m (logical n) (Lag.branch aux a b u v) →
      physical s R i p (n+1) m =
        (physical s R i p n m ^^ (z ^^ ((u ^^ l) && (v ^^ r)))) := by
  obtain ⟨test,small,odd,law⟩ := all_lower h i p m
  obtain ⟨aux,l,r,z,gate⟩ := Lag.gate odd lt hi
  refine ⟨aux,l,r,z,fun n u v e => ?_⟩
  rw [law,small _ _ e,gate]

/-- Replace the m-th logical digit by its physical site. This gives a
    bijection on every prefix even after starting at an arbitrary count. -/
def mixed (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs)
    (m start : Nat) : Ruler.Tapped.Flow.Bits :=
  fun k j => if j=m then physical s R i p (start+k) j else logical (start+k) j

theorem mixed_digits (h : Tower s d R) (i : Nat) (p : Chain.Signs) (m start : Nat) :
    Digital (mixed s R i p m start) := by
  intro j k
  rw [mixed,mixed,←Nat.add_assoc,physical_digits h i p j,logical_digits j]
  split <;> rfl

/-- Every desired lower word, old raw target and finite word of
    higher logical digits recur together, with a fixed period. -/
theorem reaches (h : Tower s d R) (i : Nat) (p : Chain.Signs)
    {m width : Nat} (lt : m<width) (start : Nat) (low high : Tape) (old : Bool) :
    ∃k<2^width,∀j,
      let n := start+(k+2^width*j)
      Agree m (logical n) low ∧ physical s R i p n m=old ∧
        ∀t,m<t → t<width → logical n t=high t := by
  let w : Tape := fun t => if t=m then old else if t<m then low t else high t
  obtain ⟨k,b,e⟩ := Lag.assign (mixed_digits h i p m start) width w
  refine ⟨k,b,fun j => ⟨?_,?_,?_⟩⟩
  · intro t l
    simpa only [mixed,w,if_neg (Nat.ne_of_lt l),if_pos l] using e j t (by omega)
  · simpa only [mixed,w,if_pos rfl] using e j m lt
  intro t l u
  simpa only [mixed,w,if_neg (Nat.ne_of_gt l),if_neg (Nat.not_lt.mpr (Nat.le_of_lt l))] using e j t u

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
