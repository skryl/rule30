import Rule30.TwinRaw

/-!
The three passes occur on increasing ordinary ticks. The same proof
also covers a pair of diagnostic writes at each of the first two
samples. The all-natural setting is proved separately below.
-/
namespace Rule30.Twin
open RingScan

def date₁ (n : Nat) := date (width n) 1
def date₂ (n : Nat) := date (width n+1) 2
def date₃ (n : Nat) := date (width n+2) 3

def read₁ (p : Program) (n : Nat) (v : Bool) := atTime (seed p n v) (date₁ n)
def read₂ (p : Program) (t : Masks) (n : Nat) (v : Bool) :=
  atTime (edit₁ t n (read₁ p n v)) (date₂ n-date₁ n)
def read₃ (p : Program) (t : Masks) (n : Nat) (v : Bool) :=
  atTime (edit₂ t n (read₂ p t n v)) (date₃ n-date₂ n)

variable {n k i : Nat} (p : Program) (t : Masks) (v : Bool)

theorem order (n : Nat) : 0<date₁ n ∧ date₁ n<date₂ n ∧ date₂ n<date₃ n := by
  have h : 7≤width n := by unfold width index;omega
  have u := Nat.lt_two_pow_self (n:=width n)
  exact ⟨by unfold date₁ date;omega,
    (wait dark (width n) (width n+1) 1 0 (by omega) (by omega) (by omega)).1,
    (wait dark (width n+1) (width n+2) 2 0 (by omega) (by omega) (by omega)).1⟩

theorem sample₁ (h : i<width n) : read₁ p n v i=scan (seed p n v) i :=
  observe _ _ _ _ (by unfold width index;omega) h

theorem sample₂ (h : i<width n) :
    read₂ p t n v i=scan (one p t n v) i := by
  have a := (wait (edit₁ t n (read₁ p n v)) (width n) (width n+1) 1 i
    (by omega) (by omega) h).2
  refine a.trans (same_prefix ?_ i h)
  intro r hr
  simp only [one,edit₁,sample₁ _ _ hr]

theorem sample₃ (h : i<width n) :
    read₃ p t n v i=scan (two p t n v) i := by
  have a := (wait (edit₂ t n (read₂ p t n v)) (width n+1) (width n+2) 2 i
    (by omega) (by omega) (by omega)).2
  refine a.trans (same_prefix ?_ i h)
  intro r hr
  simp only [two,edit₂,sample₂ _ _ _ hr]

theorem physical (h : k<n) :
    Report (read₁ p n v) (read₂ p t n v) (read₃ p t n v)
      k (p k) (t k) (carry p t v k) := by
  have r := report p t v h
  have a : index k<width n := site h (show 0<42 by decide)
  have b := site h (show 41<42 by decide)
  constructor
  · rw [sample₁ _ _ a,r.firstA]
  · rw [sample₂ _ _ _ a,r.secondA]
  · rw [sample₃ _ _ _ a,r.thirdA]
  · rw [sample₁ _ _ (by omega),r.xorB]
  · rw [sample₁ _ _ (by omega),r.copied]
  · rw [sample₁ _ _ (by omega),r.operand]
  · rw [sample₂ _ _ _ (by omega),r.equalB]
  · rw [sample₂ _ _ _ (by omega),r.branch]
  · rw [sample₃ _ _ _ (by omega),r.intermediate]
  rw [sample₃ _ _ _ b,r.output]

end Rule30.Twin
