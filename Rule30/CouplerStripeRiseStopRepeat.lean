import Rule30.CouplerStripeRiseStopBound

/-! A repeated marker has already reached the global depth limit
exactly when no deeper marker intervenes. This finite witness uses
only observations from the run, with no comparison to the seed. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {s t : Nat} {i : Int}

def Level (x : Row) (s t : Nat) (i : Int) :=
  ∀u j,s<u → u<t → Visit x (tick u) j → i≤j

theorem between (p : Pivot.Enabled x) (a : Visit x (tick s) i)
    (b : Visit x (tick t) i) (l : s<t) (z : ∃n,Rank n i) :
    ∃u j,s<u ∧ u<t ∧ Visit x (tick u) j ∧ j<i := by
  obtain ⟨m,v,f⟩ := Track.factor (t-s) (by omega)
  obtain ⟨r,k⟩ := rank m
  have e : t=s+unit m v := by unfold unit;omega
  have g := (compare p a b e k).2.2.mp rfl
  obtain ⟨n,h⟩ := z
  have w : n<m := by
    by_cases d : m≤n
    · have := k.farther h d
      omega
    omega
  have u : unit n 0<unit m v := by
    have d := Nat.pow_le_pow_right (by decide : 0<2) (show n+1≤m from w)
    rw [Nat.pow_succ] at d
    have g : 0<2^n := Nat.pow_pos (by decide)
    simp only [unit,Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.mul_add]
    omega
  have v0 := positive n 0
  obtain ⟨j,y,jl⟩ := exceeds p a h 0
  exact ⟨_,j,by omega,by omega,y,jl⟩

theorem terminal (p : Pivot.Enabled x) (l : 0<s) (a : Visit x (tick s) i)
    (b : Visit x (tick t) i) (e : s<t) : Level x s t i ↔ Last x i := by
  constructor
  · intro g
    apply (last p ⟨_,l,a⟩).mpr
    intro z
    obtain ⟨u,j,f,w,h,r⟩ := between p a b e z
    have := g _ _ f w h
    omega
  exact fun z u j f _ h => z.2 _ ⟨_,by omega,h⟩

theorem again (p : Pivot.Enabled x) (a : Visit x (tick s) i) (v : Nat) :
    ∃t,v<t ∧ s<t ∧ Visit x (tick t) i := by
  let m := v+(-i).toNat
  have l := after m 0
  have q := positive m 0
  obtain ⟨j,b⟩ := visit p (show 0<s+unit m 0 by omega)
  obtain ⟨r,k⟩ := rank m
  have g : r<i := by have := k.depth;unfold m at *;omega
  have e := (compare p a b rfl k).2.2.mpr g
  rw [e] at b
  exact ⟨_,by unfold m at *;omega,by omega,b⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
