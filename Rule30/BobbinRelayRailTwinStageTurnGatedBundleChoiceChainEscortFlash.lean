import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunContrast

/-!
A stop flag and a 53-bit instruction, one frame per bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Flash
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {i a b r k m n : Nat}

def bit (n k : Nat) := if k=0 then n==0 else n.testBit (k-1)
def tape (M : Machine) : Flow.Program :=
  fun k => (bit (Trigger.card M (k/54)) (k%54)).toNat

def Small (M : Machine) := Trigger.Supports M ∧ Trigger.width M.d≤2^53

theorem fits (M : Machine) : Trigger.Fits 3 (tape M) := by
  intro k
  rw [tape]
  cases bit _ _ <;> decide

theorem uniqueWord (x : m<2^53) (y : n<2^53)
    (t : ∀ k<54,bit m k=bit n k) : m=n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases u : i<53
  · simpa [bit] using t (i+1) (by omega)
  have v : 2^53≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x v),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y v)]

theorem bound (s : Small M) (i : Nat) : Trigger.card M i<2^53 := by
  have a := Trigger.capacity s.1 i 0
  rw [Trigger.page,Nat.zero_add] at a
  have := s.2
  omega

theorem address (s : Small M) (v : r<M.d) (y : a<Trigger.radix M.d)
    (z : b<Trigger.radix M.d) : Trigger.address M.d r a b<2^53 := by
  have := Trigger.small v y z
  have := s.2
  omega

theorem parse (s : Small M) (v : r<M.d) (y : a<Trigger.radix M.d) (z : b<Trigger.radix M.d) :
    (∀ k<54,bit (Trigger.address M.d r a b) k=bit (Trigger.card M i) k) ↔
      ¬M.done i ∧ r=i%M.d ∧ a=(Charged.line M i).a ∧ b=(Charged.line M i).b := by
  have u : (∀ k<54,bit (Trigger.address M.d r a b) k=bit (Trigger.card M i) k) ↔
      Trigger.address M.d r a b=Trigger.card M i :=
    ⟨uniqueWord (address s v y z) (bound s _),fun e _ _ => congrArg (bit · _) e⟩
  rw [u]
  by_cases l : M.done i
  · rw [(Trigger.zero M _).mpr l]
    simp [Trigger.address,Trigger.rank,l] <;> omega
  rw [Trigger.stated l,Trigger.separate v (Nat.mod_lt _ M.pos) y (s.1 _).1,and_iff_right l]

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
