import Rule30.CouplerStripeRisePairProbe

/-! The second probe compares against the saved side of the
pair. Every verdict is correct without inspecting one cell past it. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem decoder : ∀on l r a : Bool,
    (decidePair on l r a=.lt ↔ on=true ∧ (l=true ∧ r=true ∨ a=true ∧ r=true)) ∧
    (decidePair on l r a=.eq ↔ on=true ∧ ¬(l=true ∧ r=true) ∧ r=(!a)) := by decide

variable {x : Row} {s k : Nat} {a : Bool} {j : Int}

theorem check (c : Track.Clock x s) (k : Nat) (a : Bool) :
    (read x s k a=.lt ↔ Track.Meets x k a (s+k)) ∧
    (read x s k a=.eq ↔ Tie x k a (s+k)) := by
  rw [read,Track.collision,tieAt,second]
  have h := decoder (live x s k) (pair x s k).1 (pair x s k).2 a
  rw [liveIff c,both,second] at h
  exact h

theorem correct (p : Pivot.Enabled x) (l : 0<s) (z : 0<k)
    (y : Visit x (tick s) j) (a : Bool) :
    (read x (tick s) k a=.lt ↔ j<spot k a) ∧
    (read x (tick s) k a=.eq ↔ j=spot k a) ∧
    (read x (tick s) k a=.gt ↔ spot k a<j) := by
  have c : Track.Clock x (tick s) := (Track.exactClock p _).mpr ⟨s,l,rfl⟩
  obtain ⟨f,g⟩ := check c k a
  rw [strict p c z y] at f
  rw [tie p c z] at g
  have h : read x (tick s) k a=.eq ↔ j=spot k a :=
    g.trans ⟨y.unique,fun e => by rwa [←e]⟩
  refine ⟨f,h,?_⟩
  cases e : read x (tick s) k a <;> rw [e] at f h <;> simp at f h ⊢ <;> omega

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
