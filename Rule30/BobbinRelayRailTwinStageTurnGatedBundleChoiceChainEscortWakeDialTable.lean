import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialSource

/-!
A table of 2^r raw records suffices to read any later register residue directly from the two endpoint packets, without a delayed reference pulse.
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

theorem cancel (l : 0<p) (r m n : Nat) :
    (r+m)%p=(r+n)%p ↔ m%p=n%p := by
  rcases Nat.le_total n m with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [←Nat.add_assoc,←multiple l,←multiple l]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [←Nat.add_assoc,eq_comm,←multiple l,eq_comm,←multiple l]

def chart (b : Nat → Nat → Bool) (D r t : Nat) (k : Fin (2^r)) :=
  packet b r (t+D*k)

def entry (b : Nat → Nat → Bool) (D r t m : Nat) (u v : Fin r → Bool) :=
  ∃a c : Fin (2^r),chart b D r t a=u ∧ chart b D r t c=v ∧
    (a.val+m)%2^r=c.val

theorem ranked (h : banked b D) (r t n : Nat) (k : Fin (2^r)) :
    chart b D r t k=packet b r (t+D*n) ↔ k.val=n%2^r := by
  rw [chart,compare h,Nat.mod_eq_of_lt k.isLt]

theorem decode (h : banked b D) (r t a m n : Nat) :
    entry b D r t m (packet b r (t+D*a)) (packet b r (t+D*a+D*n)) ↔ m%2^r=n%2^r := by
  have l : 0<2^r := Nat.pow_pos (by decide)
  have z : (a%2^r+m)%2^r=(a+n)%2^r ↔ m%2^r=n%2^r := by
    rw [Nat.mod_add_mod,cancel l]
  rw [Nat.add_assoc,←Nat.mul_add]
  constructor
  · rintro ⟨u,v,w,y,s⟩
    rw [(ranked h ..).mp w,(ranked h ..).mp y] at s
    exact z.mp s
  intro q
  exact ⟨⟨_,Nat.mod_lt a l⟩,⟨_,Nat.mod_lt (a+n) l⟩,(ranked h ..).mpr rfl,
    (ranked h ..).mpr rfl,z.mpr q⟩

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
