import Rule30.Plan.Pass

/-!
Finite cyclic prefix sums with a finite control between passes.
The wire compiler builds an ordinary binary cyclic tag system.
Weights and emissions depend only on the current control and
letter, with the current residue also available to an emission.
-/
namespace Rule30.Drain
abbrev Word := List Bool

structure Codec (X : Type) where
  count : Nat
  index : X → Nat
  name : Nat → X
  below : ∀ x, index x<count
  recover : ∀ x, name (index x)=x

structure Machine (S A : Type) where
  states : Codec S
  alphabet : Codec A
  modulus : Nat
  positive : 0<modulus
  weight : S → A → Nat
  emit : S → Nat → A → List A
  switch : S → Nat → Option S

namespace Machine
variable {S A : Type} (m : Machine S A)

def mass (s : S) : List A → Nat
  | [] => 0
  | a::v => m.weight s a+mass s v

def out (s : S) (r : Nat) : List A → List A
  | [] => []
  | a::v => m.emit s (r%m.modulus) a ++ out s (r+m.weight s a) v

def choose (s : S) (v : List A) := m.switch s (m.mass s v%m.modulus)

/-- A finite accepting execution ends at the first stop switch. -/
inductive Stops : S → List A → Prop
  | stop {s v} : m.choose s v=none → Stops s v
  | more {s v u} : m.choose s v=some u → Stops u (m.out s 0 v) → Stops s v

theorem update {s u : S} {v : List A} (h : m.choose s v=some u) :
    m.Stops s v ↔ m.Stops u (m.out s 0 v) := by
  refine ⟨?_,.more h⟩
  intro k
  cases k with
  | stop e => rw [e] at h;contradiction
  | more e f => obtain rfl := Option.some.inj (e.symm.trans h);exact f

end Machine
end Rule30.Drain
