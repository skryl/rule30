import Rule30.CouplerStripeRiseRelayReady
import Rule30.CouplerStripeRiseRelayPhase

/-! The physical gate control can also be read as a two-site
address decision. All sites strictly between the first pin and
the origin are blank on the common dates. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def clock (m : Nat) (b : Bool) (n : Nat) :=
  2^m*2*n+(if b then 2^m else 2^m*2)

variable {x : Row} {m n e : Nat} {i : Int} {u z b : Bool}

theorem date (h : Setup m i e) (l : 0<m) (b : Bool) (n : Nat) :
    0<clock m b n-1 ∧ wait e+tick (clock m b n-1)=beat m e b n := by
  have f : 2^1≤2^m := Nat.pow_le_pow_right (by decide) l
  have := h.phase
  unfold clock wait tick beat
  rw [Rise.pulse,Pivot.period,Nat.mul_assoc 131072,Nat.mul_assoc 131072]
  cases b <;> simp only [if_true,Bool.false_eq_true,if_false] <;> omega

theorem clear (p : Pins x i e u z) (h : Setup m i e) (b : Bool) (n : Nat) :
    ∀j,i<j → j<0 → right x (beat m e b n) j=false := by
  intro j d l
  rw [(p.share h).after _ j (by omega),(h.after u b n) _ (by omega)]
  cases c : u ^^ b
  · rw [offset,if_neg (by decide),Switch.Register.start]
    exact Depth.origin _ _ l
  rw [offset,if_pos rfl,eastern h.rank _ (by omega)]
  exact Depth.origin _ _ l

theorem first (p : Pins x i e u z) (h : Setup m i e) (b : Bool) (n : Nat) :
    First (right x (beat m e b n)) i ↔ u≠b := by
  have d : right x (beat m e b n) i=true ↔ u≠b := by
    rw [p.marker h]
    cases u <;> cases b <;> decide
  exact ⟨fun y => d.mp y.bit,fun w => ⟨by have := h.rank.depth;omega,
    d.mpr w,clear p h b n⟩⟩

theorem second (p : Pins x i e u z) (h : Setup m i e) (b : Bool) (n : Nat) :
    First (right x (beat m e b n)) (i-1) ↔ u=b ∧ z≠u := by
  by_cases y : u=b
  · subst b
    have d : right x (beat m e u n) (i-1)=true ↔ z≠u := by
      rw [p.xor h]
      cases u <;> cases z <;> decide
    refine ⟨fun g => ⟨rfl,d.mp g.bit⟩,fun w => ⟨by have := h.rank.depth;omega,
      d.mpr w.2,?_⟩⟩
    intro j v g
    by_cases f : j=i
    · rw [f,p.marker h,Bool.xor_self]
    exact clear p h u n _ (by omega) g
  have d := (first p h b n).mpr y
  exact iff_of_false (fun g => by have := d.unique g;omega) (fun f => y f.1)

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
