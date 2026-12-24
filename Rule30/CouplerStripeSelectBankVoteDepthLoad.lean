import Rule30.CouplerStripeSelectBankVoteDepthSeries

/-! An independent input at the selected address changes every
read and write in its series. This works on actual finite initial
rows, without a later edit or changes to the start pattern. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
open Carrier (ray)
attribute [local irreducible] Switch.Register.right Carrier.ray

def load (p : Bool) (k : Nat) (b : Bool) : Row :=
  fun i => if i=slot k then b else base p i

theorem preserved (p : Bool) (k : Nat) (b : Bool) :
    Shared (slot k+1) (load p k b) (base p) := by
  intro i h
  rw [load,if_neg (by omega)]

theorem plain (p : Bool) (k : Nat) : load p k false=base p := by
  funext i
  by_cases h : i=slot k
  · rw [load,if_pos h,origin _ _ (by unfold slot at h;omega)]
  rw [load,if_neg h]

theorem sees (p : Bool) (k : Nat) (b : Bool) (t : Nat) :
    Launch (right (load p k b) t) ↔ t%4096=0 := by
  rw [visible ((preserved p k b).after t),launches]

theorem line (p : Bool) (k : Nat) (b : Bool) (t : Nat) :
    data (right (load p k b) t) k=(data (right (base p) t) k ^^ b) := by
  have z := Switch.Register.flip (preserved p k b) t
  rw [load,if_pos rfl,origin _ _ (by unfold slot;omega)] at z
  exact (show ∀u v b : Bool,(u ^^ v)=(b ^^ false) → u=(v ^^ b) by decide) _ _ _ z

theorem firstRead (p : Bool) (k : Nat) (b : Bool) (t : Nat) :
    ray (right (load p k b) t) k (-1)=(ray (right (base p) t) k (-1) ^^ b) := by
  have y := line p k b (t+k)
  rw [Switch.Register.add,Switch.Register.add (base p) t k] at y
  unfold data at y
  rw [Switch.Register.west,Switch.Register.west,show slot k+2*↑k= -1 by unfold slot;omega] at y
  exact y

theorem lastWrite (p : Bool) (k : Nat) (b : Bool) (t : Nat) :
    ray (right (load p k b) t) (k+3) 5=(ray (right (base p) t) (k+3) 5 ^^ b) := by
  have y := line p k b (t+(k+3))
  rw [Switch.Register.add,Switch.Register.add (base p) t (k+3),align,align] at y
  exact y

end Rule30.WriteChain.Select.Bank.Vote.Depth
