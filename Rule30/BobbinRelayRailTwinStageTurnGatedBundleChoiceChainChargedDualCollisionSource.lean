import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionLive

/-!
Unbounded observation lengths on one particular input to the fixed
interpreter. A one-instruction source increments the same register
forever.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

namespace Collision

open Rule30.DoubleRelay.Bobbin

/-- One instruction. Each source visit increments the first counter. -/
def moreX : Fin 1 → Two.Instr (Fin 1) := fun _ => .incX 0
def startX (n : Nat) : Two.Config (Fin 1) := ⟨0,n,0⟩
def inputX (n : Nat) := Universal.number moreX (startX n)
def wordX (n : Nat) := encoded (inputX n)

theorem growsX (n : Nat) : n≤inputX n := by
  have l : n≤11^n := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (by decide) _)
  have m : 0<7^(Universal.data moreX) := Nat.pow_pos (by decide)
  exact Nat.le_trans l (by
    change 11^n ≤ 7^(Universal.data moreX)*11^n*13^0*2^(3*0)*3^0*5^0
    simp only [Nat.mul_zero,Nat.pow_zero,Nat.mul_one]
    exact Nat.le_mul_of_pos_left _ m)

theorem packedX (n : Nat) : n≤wordX n := by
  have v : n≤2^(inputX n) :=
    Nat.le_trans (growsX n) (Nat.le_of_lt Nat.lt_two_pow_self)
  have u : 0<Universal.size := by rw [Universal.size_eq];decide
  change n≤Universal.entry.val+Universal.size*(2^(inputX n)*3^0)
  rw [Nat.pow_zero,Nat.mul_one]
  exact Nat.le_trans v (Nat.le_trans (Nat.le_mul_of_pos_left _ u) (Nat.le_add_left _ _))

theorem reachesX (n : Nat) :
    ∃k, iterateSource (Two.step Universal.program) (Universal.initial moreX (startX 0)) k =
      Universal.initial moreX (startX n) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨m,r⟩ := ih
    have l : ¬Two.stopped moreX (startX n) := by
      simp [Two.stopped,moreX]
    obtain ⟨k,_,t⟩ := Universal.transition moreX (startX n) l
    refine ⟨m+k,?_⟩
    have u (v : Two.Config (Fin Universal.size)) (j : Nat) :
        iterateSource (Two.step Universal.program) v (j+k) =
          iterateSource (Two.step Universal.program)
            (iterateSource (Two.step Universal.program) v j) k := by
      induction j generalizing v with
      | zero => rw [Nat.zero_add]; rfl
      | succ j ih => rw [Nat.succ_add]; exact ih _
    rw [u,r,t]
    rfl

theorem reachesWord (n : Nat) :
    ∃k, iterateSource interpreterRows.next (wordX 0) k=wordX n := by
  obtain ⟨k,h⟩ := reachesX n
  refine ⟨k,?_⟩
  have t := Two.Residue.trajectory Universal.program (Universal.initial moreX (startX 0)) k
  rw [h] at t
  exact t

end Collision

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
