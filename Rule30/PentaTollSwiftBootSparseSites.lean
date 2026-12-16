import Rule30.PentaTollSwiftBootSparseCapacity
import Rule30.PentaTollSwiftBootSparseHeld
import Rule30.PentaTollSwiftBootSparseGrow

/-! Limits for freely chosen pickup words on a fixed background.
They apply even if the support locations may depend on every bit
in the target and lie arbitrarily far to the east. They are not
lower bounds for an individually specified unary trace. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Capacity
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def Edited (x : List Nat → Row) (a : Int) :=
  ∀u v : List Nat,∀r : Nat,(∀i,i<r → (i∈u ↔ i∈v)) → ∀i : Int,i<a+↑r → x u i=x v i

theorem scope {x : List Nat → Row} {a : Int} (h : Edited x a)
    (t : Nat → Nat) (p : Nat → Int) (r d : Nat)
    (l : ∀i,i<d → p i+↑(t i)<a+↑r) : Local (fun s j=>run (x s) (t j) (p j)) r d :=
  fun s u e _ g=>upper (h s u _ e) _ _ (l _ g)

theorem solo {x : List Nat → Row} (h : Edited x 221) (b : Nat) :
    Missing (fun s i=>Solo.seen (x s) (i+1)) b (23*b+1) := by
  by_cases e : b=0
  · subst b;exact none _
  apply low _ 20 b (2*b) _ _ (by omega)
  exact scope h (fun i=>69537*(i+1)) (fun _=>220) _ _ (by intro i l;dsimp only;omega)

theorem counter (p : Solo.Profile) (b : Nat) :
    Missing (fun s i=>Solo.seen (Counter.install p s) (i+1)) b (23*b+1) :=
  solo (Counter.agree p) b

theorem groups (e : Period) (b : Nat) :
    Missing (fun s i=>Hold.sample (Held.install e s) (i+1)) b (26*b+1) := by
  by_cases a : b=0
  · subst b;exact none _
  apply low _ 23 b (2*b) _ _ (by omega)
  intro u v h j l
  exact (Held.signals e (26*b+2) (j+1) (by omega) u v
    (fun i z=>h i (by unfold Held.radius at z;omega))).1

theorem periods (e : Period) (b : Nat) (g : Nat → Nat)
    (t : ∀j,3*g j<9^36*(j+1)) :
    Missing (fun s i=>Hold.sample (Held.install e s) (g i)) b (141*b+1) := by
  by_cases a : b=0
  · subst b;exact none _
  apply low _ 139 b b _ _ (by omega)
  intro u v h j l
  have r := t j
  exact (Held.signals e (g j+1) (g j) (by omega) u v
    (fun i z=>h i (by unfold Held.radius at z;omega))).1

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Capacity
