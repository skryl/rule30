import Rule30.ForwardSlicePath

/-!
A single prescribed physical walk reads a full period of each ray.
It advances one cell right per tick except for isolated pauses.
Its lag is unbounded, but logarithmic. Each requested bit below is
one raw sample. This version never integrates earlier layers.
-/
namespace Rule30.ForwardSlice
open Ruler (frame)

def span (k : Nat) := 2^(k+1)
def slot (k t : Nat) := span k+t%span k
def lag (t : Nat) := (t/2).log2
def route (x : Row) (a : Int) : Lane := fun t => run x t (site a lag t)
def visit (y : Lane) (k t : Nat) := y (slot k t)

theorem positive (k : Nat) : 0<span k := Nat.two_pow_pos _

theorem expand (k : Nat) : span (k+1)=2*span k := by
  rw [span,span,Nat.pow_succ _ (k+1),Nat.mul_comm]

theorem block (k t : Nat) : span k ≤ slot k t ∧ slot k t<span (k+1) := by
  rw [slot,expand]
  have := Nat.mod_lt t (positive k)
  omega

theorem order {k l : Nat} (e : k<l) (t u : Nat) : slot k t < slot l u :=
  Nat.lt_of_lt_of_le (block _ _).2
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : k+1+1≤l+1))
      (block _ _).1)

theorem band {k t : Nat} (lo : span k≤t) (hi : t<span (k+1)) : lag t=k := by
  rw [expand] at hi
  rw [span,Nat.pow_succ] at lo hi
  have := Nat.two_pow_pos k
  have n : t/2≠0 := by omega
  have a := (Nat.le_log2 n).mpr (by omega : 2^k≤t/2)
  have b := (Nat.log2_lt n).mpr (by rw [Nat.pow_succ];omega : t/2 < 2^(k+1))
  unfold lag
  omega

theorem slow (t : Nat) : lag t≤lag (t+1) ∧ lag (t+1)≤lag t+1 := by
  by_cases h : t<2
  · rcases show t=0 ∨ t=1 by omega with rfl|rfl <;> simp [lag,Nat.log2]
  have n : t/2≠0 := by omega
  have m : (t+1)/2≠0 := by omega
  have a := (Nat.le_log2 n).mp (Nat.le_refl _)
  have b := (Nat.log2_lt n).mp (Nat.lt_succ_self _)
  unfold lag
  exact ⟨(Nat.le_log2 m).mpr (by omega),
    Nat.le_of_lt_succ ((Nat.log2_lt m).mpr (by
      rw [Nat.pow_succ _ ((t/2).log2+1)];omega))⟩

theorem walk : Legal lag := by
  refine ⟨by simp [lag,Nat.log2],fun t => ?_⟩
  have := slow t
  omega

theorem movement (a : Int) (t : Nat) :
    site a lag (t+1)=site a lag t ∨ site a lag (t+1)=site a lag t+1 := by
  have := slow t
  unfold site
  omega

theorem atSlot (k t : Nat) : lag (slot k t)=k := band (block ..).1 (block ..).2

theorem reaches (k : Nat) : ∃ t, ∀ u≥t, k≤lag u := by
  refine ⟨slot k 0,fun u h => ?_⟩
  exact (atSlot k 0) ▸ walk.monotone h

variable {x : Row} {a : Int}

theorem cycle (h : blank x a) (k t : Nat) :
    ray x (a-k) (t+span k)=ray x (a-k) t := by
  have u := Cascade.prefix_period x a h (k+1) t k (by omega)
  unfold Cascade.frame at u
  rw [show a+↑(t+2^(k+1):Nat)-↑k=a-↑k+↑(t+span k:Nat) by unfold span;omega,
    show a+↑t-↑k=a-↑k+↑t by omega] at u
  exact u

theorem short (h : blank x a) (k t : Nat) :
    ray x (a-k) (t%span k)=ray x (a-k) t := by
  have f (n : Nat) : ray x (a-k) (t%span k+span k*n)=ray x (a-k) (t%span k) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,cycle h,ih]
  have z := f (t/span k)
  rw [Nat.mod_add_div] at z
  exact z.symm

theorem direct (h : blank x a) (k t : Nat) :
    visit (route x a) k t=frame x t (a-k) := by
  rw [visit,route,site,atSlot]
  change ray x (a-k) (slot k t)=_
  rw [slot,Nat.add_comm (span k),cycle h,short h]
  rfl

theorem agreement (h : blank x a) (k t : Nat) :
    visit (route x a) k t=read (still (column x a)) k t := by
  rw [direct h,exact h (stationary x a)]
  rfl

end Rule30.ForwardSlice
