import Rule30.CouplerStripeRiseLimitSpacing

/-! The next exact occurrence of any visited marker is on a
power-of-two clock stride, even on an edited input that has no
fixed integer phase relative to the original seed. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Threshold (i : Int) (n : Nat) :=
  ∀m j,Rank m j → (j<i ↔ n≤m)

variable {x : Row} {n m s t : Nat} {i j : Int}

theorem threshold (i : Int) : ∃n,Threshold i n := by
  have aux : ∀m : Nat,∀j,Rank m j → j<i → ∃n,Threshold i n := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro j h l
      by_cases w : ∃n r,n<m ∧ Rank n r ∧ r<i
      · obtain ⟨n,r,u,k,e⟩ := w
        exact ih n u r k e
      refine ⟨m,?_⟩
      intro n r k
      constructor
      · intro b
        by_cases d : n<m
        · exact False.elim (w ⟨n,r,d,k,b⟩)
        omega
      intro e
      have := h.farther k e
      omega
  obtain ⟨j,h⟩ := rank (-i).toNat
  exact aux _ j h (by have := h.depth;omega)

theorem Hole.stride (h : Hole m i) : Threshold i (m+1) :=
  fun _ _ p => (h.separates p).2

theorem divides (n m v : Nat) : 2^n ∣ unit m v ↔ n≤m := by
  constructor
  · intro w
    by_cases h : n≤m
    · exact h
    have e := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show m+1≤n by omega)) w
    obtain ⟨b,g⟩ := e
    rw [unit,Nat.pow_succ,Nat.mul_assoc] at g
    have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) g
    omega
  intro e
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 e) (Nat.dvd_mul_right _ _)

theorem schedule (p : Pivot.Enabled x) (r : Mismatch x s 0 i) (h : Threshold i n)
    (l : s<t) : Visit x (tick t) i ↔ 2^n ∣ (t-s) := by
  obtain ⟨m,v,y⟩ := Track.factor (t-s) (by omega)
  have e : t-s=unit m v := y
  rw [e,divides]
  obtain ⟨j,k⟩ := rank m
  obtain ⟨a,u⟩ := visit p (show 0<t by omega)
  have g := r.compare (v:=v) p k u (by omega)
  rw [←h m j k]
  constructor
  · intro w
    have := w.unique u
    omega
  intro d
  rwa [←g.2.1 d]

theorem interval (p : Pivot.Enabled x) (r : Visit x (tick s) i) (h : Threshold i n)
    (l : s<t) : Visit x (tick t) i ↔ 2^n ∣ (t-s) :=
  schedule p (reference p r) h l

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay
