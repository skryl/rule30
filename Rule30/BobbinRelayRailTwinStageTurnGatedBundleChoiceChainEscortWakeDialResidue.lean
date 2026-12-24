import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialCount

/-!
The same raw bits give a complete residue code. No input-specific decoding table is needed to compare with a proposed residue.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Dial

variable {D p : Nat} {b : Nat → Nat → Bool}

theorem multiple (l : 0<p) (n k : Nat) : p ∣ k ↔ (n+k)%p=n%p := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [Nat.add_mul_mod_self_left]
  intro e
  have a := Nat.mod_add_div n p
  have u := Nat.mod_add_div (n+k) p
  have v := Tag.Return.Needle.grow l (Nat.le_add_right n k)
  obtain ⟨m,y⟩ := Nat.exists_eq_add_of_le v
  rw [y,Nat.mul_add] at u
  exact ⟨m,by omega⟩

theorem compareLater (h : banked b D) (r t n k : Nat) :
    packet b r (t+D*(n+k))=packet b r (t+D*n) ↔ (n+k)%2^r=n%2^r := by
  rw [Nat.mul_add,←Nat.add_assoc,measures h,multiple (Nat.pow_pos (by decide))]

theorem compare (h : banked b D) (r t n m : Nat) :
    packet b r (t+D*n)=packet b r (t+D*m) ↔ n%2^r=m%2^r := by
  rcases Nat.le_total n m with l|l
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [eq_comm,compareLater h,eq_comm]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  exact compareLater h r t m k

theorem injective (h : banked b D) (r t : Nat) :
    ∀n m : Fin (2^r),packet b r (t+D*n)=packet b r (t+D*m) → n=m := by
  intro n m e
  rw [compare h,Nat.mod_eq_of_lt n.isLt,Nat.mod_eq_of_lt m.isLt] at e
  exact Fin.ext e

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
