import Rule30.CouplerStripeRiseRelayPins

/-! Odd and even multiples of the half-period give opposite
branches for the same first input. On the low branch the second
input has been combined with the first by XOR. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def beat (m e : Nat) (b : Bool) (n : Nat) :=
  Rise.pulse m*2*n + (if b then Rise.pulse m else Rise.pulse m*2) - e

variable {m n e : Nat} {i j : Int} {x : Row} {u z : Bool}

theorem Setup.equation (h : Setup m i e) (u b : Bool) (n : Nat) :
    ∃v,offset m u+e+beat m e b n=Rise.pulse m*2*v+offset m (u ^^ b) := by
  have l : 0<Rise.pulse m := by rw [Rise.pulse,Pivot.period];exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have := h.phase
  cases u <;> cases b
  · exact ⟨n+1,by simp [beat,offset,Nat.mul_succ];omega⟩
  · exact ⟨n,by simp [beat,offset];omega⟩
  · exact ⟨n+1,by simp [beat,offset,Nat.mul_succ];omega⟩
  · exact ⟨n+1,by simp [beat,offset,Nat.mul_succ];omega⟩

theorem Setup.after (h : Setup m i e) (u b : Bool) (n : Nat) :
    Shared (i-1) (right (reference m e u) (beat m e b n))
      (right seed (offset m (u ^^ b))) := by
  obtain ⟨v,f⟩ := h.equation u b n
  rw [reference,←Switch.Register.add,f]
  exact (h.period.times v).later _

theorem Setup.head (h : Setup m i e) (c : Bool) :
    right seed (offset m c) i=c := by
  have d := h.rank.depth
  cases c with
  | false =>
    rw [offset,if_neg (by decide),Switch.Register.start]
    exact Depth.origin _ _ (by omega)
  | true =>
    obtain ⟨k,b,r,w⟩ := h.rank
    rw [offset,if_pos rfl,←w]
    exact r.2.mark

theorem Pins.marker (p : Pins x i e u z) (h : Setup m i e) (b : Bool) (n : Nat) :
    right x (beat m e b n) i=(u ^^ b) := by
  rw [(p.share h).after _ i (Int.le_refl _),(h.after u b n) _ (by omega),h.head]

theorem Pins.xor (p : Pins x i e u z) (h : Setup m i e) (n : Nat) :
    right x (beat m e u n) (i-1)=(z ^^ u) := by
  have g := p.transfer h (beat m e u n)
  rw [(h.after u u n) _ (by omega),Bool.xor_self,offset,if_neg (by decide),
    Switch.Register.start,seed,Depth.origin _ _ (by have := h.rank.depth;omega),Bool.xor_false] at g
  exact g

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
