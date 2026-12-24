import Rule30.CouplerStripeSelectBankVoteDepthGap

/-! In the west-moving frame the marker advances two places
per tick. The one or two following payloads invert each tick
until the marker first reaches the receiver. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
attribute [local irreducible] Carrier.ray

variable {x : Row} {k : Nat} {a : Bool}

theorem blankBefore (g : Gap x k a) (t : Nat) (i : Int)
    (l : spot k a+2*↑t<i) (u : i<0) : ray x t i=false := by
  induction t generalizing i with
  | zero =>
    rw [ray,Rule30.run,Int.natCast_zero,Int.sub_zero]
    exact g.clear _ (by omega) u
  | succ t ih =>
    rw [Carrier.advance,ih _ (by omega) (by omega),ih _ (by omega) (by omega),
      ih i (by omega) u]
    rfl

theorem moving (g : Gap x k a) (t : Nat) (l : t<k) : ray x t (spot k a+2*↑t)=true := by
  have f := nearSpot k a
  induction t with
  | zero => simpa [ray,Rule30.run] using g.mark
  | succ t ih =>
    rw [Carrier.advance,show spot k a+2*↑(t+1:Nat)-2=spot k a+2*↑t by omega,ih (by omega),
      blankBefore g t _ (by omega) (by omega),blankBefore g t _ (by omega) (by omega)]
    rfl

theorem follows (g : Gap x k a) (s : Int) (u : s+1=spot k a ∨ s+2=spot k a)
    (t : Nat) (l : t≤k) : ray x t (s+2*↑t)=bit (x s) t := by
  induction t with
  | zero => simp [ray,Rule30.run,bit,odd]
  | succ t ih =>
    have m := moving g t (by omega)
    rw [Carrier.advance,show s+2*↑(t+1:Nat)-2=s+2*↑t by omega,ih (by omega),nextBit]
    rcases u with h|h
    · rw [show s+2*↑(t+1:Nat)-1=spot k a+2*↑t by omega,m]
      simp [Rule30.localRule]
    rw [show s+2*↑(t+1:Nat)=spot k a+2*↑t by omega,m]
    simp [Rule30.localRule]

theorem payload (g : Gap x k a) : ray x k (-1)=bit (data x k) k := by
  have l := nearSpot k a
  have y := follows g (slot k) (by unfold slot;omega) k (Nat.le_refl _)
  rw [show slot k+2*↑k= -1 by unfold slot;omega] at y
  exact y

theorem second (g : Gap x k true) : ray x k 0=bit (other x k) k := by
  have y := follows g (-2*↑k) (Or.inl (by simp [spot])) k (Nat.le_refl _)
  rw [show (-2:Int)*↑k+2*↑k=0 by omega] at y
  exact y

end Rule30.WriteChain.Select.Bank.Vote.Depth
