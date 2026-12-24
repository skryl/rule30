import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDispatchPrefix

/-!
At every candidate sample the two-dimensional address and front credit
drift apart strictly on both sides of one frame.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Dispatch
open Two.Residue (Machine)
open Balanced (Room bank scale beat sampleStage linePort bounded wire channels)

open Charged.Dual.Collision (slotAt)

variable {M : Machine} {G i k a : Nat}

def rail (G k : Nat) := beat G k (charge G*k)
def date (G k a : Nat) := charge G*k+a+2
def guardAt (G k a : Nat) :=
  Flow.Paths.join (rail G k) (15990*G+14865*a+15660,23483*G+21796*a+22916)

theorem beforeSlot (l : a<G) (v : k<i) : sampleStage G k a<Balanced.base G i := by
  have e := Nat.mul_le_mul_left (G+G) (Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt v))
  rw [Nat.mul_succ 4,Nat.mul_add] at e
  dsimp only [sampleStage,Balanced.base]
  omega

theorem afterSlot (a : Nat) (v : i≤k) : Balanced.base G i≤sampleStage G k a := by
  exact Nat.le_trans (Nat.mul_le_mul_left (G+G) (Nat.mul_le_mul_left 4 v)) (Nat.le_add_right ..)

theorem position (h : Room M G) (g : 2≤G) (i k : Nat) (l : a<G) :
    guardAt G k a=slotAt (script M G i) (sampleStage G k a) (date G k a) := by
  have y : Tag.Return.fuel (script M G i) (sampleStage G k a)=G*(4*k)+G := by
    rcases Nat.lt_or_ge k i with v|v
    · rw [before M (Nat.le_of_lt (beforeSlot l v)),(Balanced.draining (enough g) k l).2.2]
    rw [(aligned h g (afterSlot a v)).2.2,(Balanced.draining h k l).2.2]
  dsimp only [guardAt,rail,beat,Tag.Return.Needle.stamp,Flow.Paths.join,slotAt,date]
  rw [(Tag.Return.motion ..).1,(Tag.Return.motion ..).2,y]
  dsimp only [sampleStage,Balanced.base]
  rw [Nat.add_mul G G]
  apply Prod.ext <;> dsimp <;> omega

theorem drift (g : 2≤G) (v : i<k) :
    charge G*k+2+scale G*i ≤ charge G*i+scale G*k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le v
  have t₁ := Nat.mul_le_mul_right t (show charge G≤scale G by unfold charge scale;omega)
  have t₂ : charge G+2≤scale G := by unfold charge scale;omega
  rw [Nat.mul_add (charge G),Nat.mul_add (scale G),Nat.mul_succ,Nat.mul_succ]
  omega

theorem misses (h : Room M G) (g : 2≤G) (l : a<G) (v : k≠i) :
    let u := script M G i
    let r := sampleStage G k a
    let j := Balanced.base G i
    date G k a<credit (charge G*i+Flow.earned u j r) (Flow.state u j r) := by
  dsimp only [date,credit]
  rcases Nat.lt_or_gt_of_ne v with t|t
  · have e := Nat.mul_le_mul_left (charge G) (Nat.succ_le_of_lt t)
    rw [Nat.mul_succ] at e
    have z : charge G=G+2 := rfl
    omega
  have b := (aligned h g (afterSlot a (Nat.le_of_lt t))).2.1
  rw [(Balanced.draining h k l).2.1] at b
  have e := drift g t
  omega

theorem center (h : Room M G) (g : 2≤G) (i : Nat) (l : a<G) :
    let u := script M G i
    let r := sampleStage G i a
    let j := Balanced.base G i
    let w := Charged.opcode M i
    Flow.state u j r=w-a ∧ Flow.earned u j r=max w a+1 := by
  have t := aligned h g (afterSlot a (Nat.le_refl i))
  have b := Balanced.draining h i l
  exact ⟨Eq.trans t.1 b.1,by have te := t.2.1;have be := b.2.1;omega⟩

end Dispatch

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
