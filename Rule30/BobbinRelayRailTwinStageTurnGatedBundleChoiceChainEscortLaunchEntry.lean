import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchPrep

/-!
Choose a large inert factor to cover the fixed command window at every live visit. No run time bound enters the loader.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Launch

open Two.Ray (Label Table)
variable {m : Nat}

def factor (G : Nat) := 6*(horizon G+13)+1

theorem clean (G : Nat) : Spine.clean (factor G) := by
  unfold factor Spine.clean
  omega

theorem six (x : Nat) : ∃k,Two.Prime.pack (x+1) 1=6*k := by
  refine ⟨2^x,?_⟩
  rw [Two.Prime.pack,Nat.pow_succ,Nat.pow_one]
  omega

theorem aligned (G m x : Nat) : Spine.encode (factor G) (boot m x)%Two.Residue.radix (m+2)=0 := by
  obtain ⟨k,e⟩ := six x
  have z : Two.Prime.pack (x+1) 1>0 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have y : 6≤factor G*k := by
    have a := Nat.le_mul_of_pos_right (factor G) (show 0<k by omega)
    unfold factor at *
    omega
  have b : Spine.value (factor G) (x+1) 1=6*(factor G*k-2) := by
    rw [Spine.value,e,Nat.mul_left_comm]
    omega
  rw [Spine.encode,Two.Residue.write,boot]
  dsimp only
  rw [b,Nat.zero_add,←Nat.mul_assoc,Two.Residue.radix,Nat.mul_mod_right]

theorem large (G m x : Nat) : horizon G≤Spine.encode (factor G) (boot m x) := by
  have z : Two.Prime.pack (x+1) 1>0 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have y := Nat.le_mul_of_pos_right (factor G) z
  have b : horizon G≤Spine.value (factor G) (x+1) 1 := by
    rw [Spine.value]
    unfold factor at *
    omega
  rw [Spine.encode,Two.Residue.write,boot]
  dsimp only
  rw [Nat.zero_add]
  exact Nat.le_trans b (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem initialState (u : Table m) (e : Label m) (x : Nat) :
    let M := Spine.compile (prep u e)
    let G := Spine.budget M.d
    let i := Spine.encode (factor G) (boot m x)
    Live (home (Balanced.inputRow M G i)) M G i :=
  ⟨large _ m x,origin (Balanced.loadedRow ..) (aligned _ m x)⟩

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
