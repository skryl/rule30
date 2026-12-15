import Rule30.TwoColumnRegionCascade

/-! A numerical quadratic upper bound for a fixed table and ranking.
The constant can grow with rank. -/
namespace Rule30.Two.Column.Path.Region
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {b h i t n : Nat}
variable {r : Rank m}

def scales (f : Nat → Nat) :=
  ∀ a b k, 0<k → a≤b*k → f a≤f b*k

def square (f : Nat → Nat) :=
  ∀ a b k, 0<k → a≤b*k → f a≤f b*(k*k)

theorem variable_size : scales (fun n => n) := fun _ _ _ _ l => l

theorem flat (i : Nat) : scales (fun _ => i) := by
  intro a b k e _
  have := Nat.mul_le_mul_left i (show 1≤k by omega)
  simpa using this

variable {f g : Nat → Nat}

theorem scales.add (d : scales f) (e : scales g) : scales (fun x => f x+g x) := by
  intro a b k h l
  rw [Nat.add_mul]
  exact Nat.add_le_add (d _ _ _ h l) (e _ _ _ h l)

theorem scales.times (i : Nat) (d : scales f) : scales (fun x => i*f x) := by
  intro a b k h l
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (d _ _ _ h l)

theorem scales.max (d : scales f) (e : scales g) : scales (fun x => Nat.max (f x) (g x)) := by
  intro a b k h l
  apply Nat.max_le.mpr
  exact ⟨Nat.le_trans (d _ _ _ h l) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)),
    Nat.le_trans (e _ _ _ h l) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))⟩

theorem scales.product (d : scales f) (e : scales g) : square (fun x => f x*g x) := by
  intro a b k h l
  rw [Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul (d _ _ _ h l) (e _ _ _ h l)

theorem scales.widen (d : scales f) : square f := by
  intro a b k h l
  exact Nat.le_trans (d _ _ _ h l) (Nat.mul_le_mul_left _ (flat k a b k h l))

theorem square.times (i : Nat) (d : square f) : square (fun x => i*f x) := by
  intro a b k h l
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (d _ _ _ h l)

theorem square.add (d : square f) (e : square g) : square (fun x => f x+g x) := by
  intro a b k h l
  rw [Nat.add_mul]
  exact Nat.add_le_add (d _ _ _ h l) (e _ _ _ h l)

theorem square.max (d : square f) (e : square g) : square (fun x => Nat.max (f x) (g x)) := by
  intro a b k h l
  apply Nat.max_le.mpr
  exact ⟨Nat.le_trans (d _ _ _ h l) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)),
    Nat.le_trans (e _ _ _ h l) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))⟩

theorem square.after (d : square f) (e : scales g) : square (fun x => f (g x)) :=
  fun _ _ _ h l => d _ _ _ h (e _ _ _ h l)

theorem x_range (m : Nat) : scales (Blind.rangeX m) :=
  variable_size.add ((variable_size.add (flat (m+1))).times (m+1))

theorem tail (m : Nat) :
    scales (fun b => (m+1)*(Blind.rangeX m b+(m+1)+1)) :=
  (((x_range m).add (flat (m+1))).add (flat 1)).times _

theorem height (m : Nat) : scales (Height.stages m) :=
  (variable_size.times _).times _

theorem band (m : Nat) : scales (fun b => Height.width m (2*b+25)) := by
  have e := (variable_size.times 2).add (flat 25)
  exact e.add (e.times _)

theorem linear (m : Nat) : scales (capacity m) :=
  (variable_size.add (height m)).max ((band m).max ((x_range m).add (tail m)))

theorem cost (m : Nat) : square (Transfer.cutoff m) := by
  have w := (band m).product (band m)
  have e := ((x_range m).times (m+1)).product (variable_size.add (flat (m+1)))
  unfold Transfer.cutoff
  simp only [Nat.mul_comm _ 2]
  exact ((height m).widen.max (e.add (tail m).widen)).max (w.times _)

theorem scaling (m n : Nat) : square (budget m n) := by
  induction n with
  | zero => exact (flat 0).widen
  | succ n ih => exact (cost m).add (ih.after (linear m))

theorem quadratic (m n b : Nat) (v : 0<b) : budget m n b≤budget m n 1*(b*b) :=
  scaling m n b 1 b v (by simp)

end Rule30.Two.Column.Path.Region
