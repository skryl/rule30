import Rule30.ComplexitySweep

/-!
A shifted numeric code for branching programs. The detector may change
the count by a deterministic amount. Bound the variation of that change
independently of the number of program layers. At each instruction one
position is consumed and one new gap is introduced at the far end.
-/
namespace Rule30.Complexity.Sweep.Drift
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option Elab.async false

variable {α : Type} {n δ : Nat} {f : Nat → Nat}

def pitch (n δ : Nat) := 1 + δ*(2*n)
def stretch (n δ : Nat) := 1 + δ*(4*n)
def limit (n δ : Nat) := stretch n δ * (2*n)

/-- The displacement f i - i has oscillation at most δ across the field. -/
def Bounded (n δ : Nat) (f : Nat → Nat) :=
  ∀ i j, i ≤ limit n δ → j ≤ limit n δ → f i + j ≤ f j + i + δ

structure Code (n δ : Nat) where
  p : Nat → Nat
  zero : p 0 = 0
  lo : ∀ i, i < 2*n → p i + 1 + δ*(i+1) ≤ p (i+1)
  hi : ∀ i, i < 2*n → p (i+1) + δ*i ≤ p i + stretch n δ

def initial (n δ : Nat) : Code n δ where
  p := fun i => pitch n δ * i
  zero := Nat.mul_zero _
  lo := by
    intro i h
    rw [Nat.mul_succ (pitch n δ)]
    have := Nat.mul_le_mul_left δ (show i+1 ≤ 2*n by omega)
    unfold pitch
    omega
  hi := by
    intro i h
    rw [Nat.mul_succ (pitch n δ)]
    have a := Nat.mul_le_mul_left δ (show i+2*n ≤ 4*n by omega)
    rw [Nat.mul_add] at a
    unfold pitch stretch
    omega

namespace Code
variable (c : Code n δ)

theorem bound (i : Nat) (h : i ≤ 2*n) : c.p i ≤ limit n δ := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left (stretch n δ) h)
  induction i with
  | zero => simp [c.zero]
  | succ i ih =>
    rw [Nat.mul_succ]
    have := ih (by omega)
    have := c.hi i (by omega)
    omega

theorem test (i : Nat) (h : i ≤ 2*n) : c.p i=0 ↔ i=0 := by
  cases i with
  | zero => simp [c.zero]
  | succ i => have := c.lo i (by omega); omega

theorem moved (b : Bounded n δ f) (i : Nat) (h : i < 2*n) :
    f (c.p i) + 1 + δ*i ≤ f (c.p (i+1)) ∧
    f (c.p (i+1)) + δ*i ≤ f (c.p i) + stretch n δ + δ := by
  have u := c.lo i h
  rw [Nat.mul_succ] at u
  have := c.hi i h
  have s := c.bound i (by omega)
  have t := c.bound (i+1) h
  have := b _ _ s t
  have := b _ _ t s
  omega

theorem ordered (b : Bounded n δ f) {i j : Nat} (e : i≤j) (h : j≤2*n) :
    f (c.p i) ≤ f (c.p j) := by
  induction j with
  | zero => rw [show i=0 by omega]; omega
  | succ j ih =>
    by_cases same : i=j+1
    · rw [same]; omega
    have := ih (by omega) (by omega)
    have := (c.moved b j h).1
    omega

def shift (f : Nat → Nat) (i : Nat) :=
  f (c.p (min i (2*n-1)+1)) - f (c.p 1) + pitch n δ * (i-(2*n-1))

theorem shift_small (b : Bounded n δ f) (i : Nat) (h : i < 2*n) :
    c.shift f i + f (c.p 1) = f (c.p (i+1)) := by
  have := c.ordered b (i:=1) (j:=i+1) (by omega) h
  rw [shift,Nat.min_eq_left (by omega),show i-(2*n-1)=0 by omega]
  simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_add_cancel this]

def next (b : Bounded n δ f) : Code n δ where
  p := c.shift f
  zero := by simp [shift]
  lo := by
    intro i h
    by_cases q : i+1 < 2*n
    · have := c.shift_small b i h
      have := c.shift_small b (i+1) q
      have := (c.moved b (i+1) q).1
      omega
    rw [shift,shift,Nat.min_eq_left (show i≤2*n-1 by omega),
      Nat.min_eq_right (show 2*n-1≤i+1 by omega),show i=2*n-1 by omega]
    simp only [Nat.sub_self,Nat.add_sub_cancel_left,Nat.mul_zero,Nat.mul_one]
    rw [show 2*n-1+1=2*n by omega]
    unfold pitch
    omega
  hi := by
    intro i h
    by_cases q : i+1 < 2*n
    · have := c.shift_small b i h
      have := c.shift_small b (i+1) q
      have r := (c.moved b (i+1) q).2
      rw [Nat.mul_succ] at r
      omega
    have a := Nat.mul_le_mul_left δ (show 2*n-1+2*n ≤ 4*n by omega)
    rw [Nat.mul_add] at a
    rw [shift,shift,Nat.min_eq_right (show 2*n-1≤i+1 by omega),
      Nat.min_eq_left (show i≤2*n-1 by omega),show i=2*n-1 by omega]
    simp only [Nat.sub_self,Nat.add_sub_cancel_left,Nat.mul_zero,Nat.mul_one]
    unfold pitch stretch
    omega

end Code

end Rule30.Complexity.Sweep.Drift
