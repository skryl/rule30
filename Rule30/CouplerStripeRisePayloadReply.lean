import Rule30.CouplerStripeRisePayloadSlots

/-! At a skipped data slot the physical complement from the
earlier scan determines whether the very next record stops there.
The sign of the transport is fixed by that rank alone. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def polarity (m k : Nat) (a : Bool) :=
  Rise.first seed (Rise.pulse m) k a

variable {m k n : Nat} {i : Int} {a : Bool} {x : Row}

theorem earlierThan (h : Hole m (slot k)) (v : Rank (m+1) i) : i<slot k :=
  ((h.separates v).2.mpr (by omega))

theorem empty (h : Hole m (slot k)) :
    right seed (Rise.pulse (m+1)) (slot k)=false := by
  obtain ⟨j,b,g⟩ := Rise.existsAt (m+1)
  have u := earlierThan h (i:=spot j b) ⟨j,b,g,rfl⟩
  exact g.2.clear _ u (Flow.negative k)

theorem reply (f : Rise.Patch x k n) (m : Nat) (a : Bool) :
    (Rise.first x (Rise.pulse m) k a ^^ polarity m k a)=x (slot k) := by
  have u := Switch.Register.flip (Flow.outside f) (Rise.start (Rise.pulse m) k a)
  rw [Depth.origin true (slot k) (Flow.negative k),Bool.xor_false] at u
  rw [polarity,Rise.readFirst,Rise.readFirst]
  exact u

theorem carried (h : Hole m (slot k)) (f : Rise.Patch x k n) (a : Bool) :
    right x (Rise.pulse (m+1)) (slot k)=
      (Rise.first x (Rise.pulse m) k a ^^ polarity m k a) := by
  have u := Switch.Register.flip (Flow.outside f) (Rise.pulse (m+1))
  rw [Depth.origin true (slot k) (Flow.negative k),Bool.xor_false] at u
  change (right x (Rise.pulse (m+1)) (slot k) ^^ right seed (Rise.pulse (m+1)) (slot k))=_ at u
  rw [empty h,Bool.xor_false] at u
  rwa [reply f]

theorem set (f : Rise.Patch x k n) (b : x (slot k)=true) :
    First x (slot k) :=
  ⟨Flow.negative k,b,fun j h e =>
    (Flow.outside f j (by omega)).trans (Depth.origin _ _ e)⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
