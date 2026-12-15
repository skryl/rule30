import Rule30.DoubleTapeThreeEndStock

/-! Periodic access to a counter gives periodic zero observations
even when the counter itself grows without bound. It suffices that
two runs a period apart preserve either order at the next tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Schedule
open Rule30.Two
set_option Elab.async false

variable {x : Nat → Nat} {d s i : Nat}

def Ordered (x : Nat → Nat) (d : Nat) :=
  ∀ i, (x i≤x (i+d) → x (i+1)≤x (i+1+d)) ∧
       (x (i+d)≤x i → x (i+1+d)≤x (i+1))

theorem Ordered.forward (h : Ordered x d) (le : s≤i) :
    (x s≤x (s+d) → x i≤x (i+d)) ∧ (x (s+d)≤x s → x (i+d)≤x i) := by
  induction le with
  | refl => exact ⟨id,id⟩
  | @step i _ ih =>
    exact ⟨fun r => (h i).1 (ih.1 r),fun r => (h i).2 (ih.2 r)⟩

theorem Ordered.rising (h : Ordered x d) (a : x s≤x (s+d)) (le : s+d≤i) :
    x (i+d)=0 ↔ x i=0 := by
  have r := (h.forward (show s≤i by omega)).1 a
  constructor
  · omega
  intro z
  have e : x (i-d+d)≤x (i-d) := by rw [Nat.sub_add_cancel (by omega),z];omega
  have v := (h.forward (Nat.sub_le i d)).2 e
  omega

theorem Ordered.bounded (h : Ordered x d) (n : Nat) (a : x s≤n)
    (le : s+(n+1)*d≤i) : x (i+d)=0 ↔ x i=0 := by
  induction n generalizing s with
  | zero =>
    exact h.rising (by omega : x s≤x (s+d)) (by simpa using le)
  | succ n ih =>
    rw [Nat.succ_mul] at le
    by_cases r : x s≤x (s+d)
    · exact h.rising r (by omega)
    exact ih (s:=s+d) (by omega) (by omega)

theorem Ordered.zero (h : Ordered x d) (le : (x 0+1)*d≤i) : x (i+d)=0 ↔ x i=0 :=
  h.bounded (x 0) (Nat.le_refl _) (by omega)

def walk (f : Nat → Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | j+1 => f j (walk f a j)

theorem walk.ordered (f : Nat → Nat → Nat) (a : Nat)
    (rep : ∀ i, f (i+d)=f i) (mono : ∀ i u v, u≤v → f i u≤f i v) :
    Ordered (walk f a) d := by
  intro i
  rw [show i+1+d=i+d+1 by omega,walk,walk,rep]
  exact ⟨mono i _ _,mono i _ _⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Schedule
