import Rule30.TransitSweepCone

/-!
A chosen launch can be moved to time zero with an ordinary finite
patch on blank tails. The scan also has a sharp qualitative limit.
For a fixed device and stage, varying just the initial launch leaves
at most two alternatives after a sufficiently long scan. The stage
calibrations themselves can keep changing.
-/
namespace Rule30.Transit.Sweep
open Carrier (ray)
open Center (Edge)

def seed (d : Device) (n q : Nat) := ray d.row (moment d n q)

variable (d : Device) (n q : Nat)

theorem seed.finite {b : Int} (stop : ∀ j, b<j → d.row j=false) :
    Edge (seed d n q) d.a ∧
      (∀ j, b+2*moment d n q<j → seed d n q j=false) ∧
      (∀ t, ray (seed d n q) t=ray d.row (moment d n q+t)) := by
  have high (t : Nat) (j : Int) (lo : b+2*t<j) : ray d.row t j=false := by
    induction t generalizing j with
    | zero => rw [Wake.start];exact stop _ (by omega)
    | succ t ih =>
      rw [Carrier.advance,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
      rfl
  exact ⟨Wake.edge d.live _,high _,fun t => (Carrier.add ..).symm⟩

theorem shrink (i : Nat) :
    visit d n q i≤1 ∨ visit d n q i+i≤q := by
  induction i with
  | zero => exact Or.inr (Nat.le_refl _)
  | succ i ih =>
    have h := correction.small d (n+i) (visit d n q i%4)
    rw [visit,route]
    omega

theorem limit (i : Nat) (lo : q≤i) :
    state d n q i=bank d (n+i) 0 ∨ state d n q i=bank d (n+i) 1 := by
  have h := shrink d n q i
  rcases (show visit d n q i=0 ∨ visit d n q i=1 by omega) with e|e
  · left;rw [state,e]
  right;rw [state,e]

end Rule30.Transit.Sweep
