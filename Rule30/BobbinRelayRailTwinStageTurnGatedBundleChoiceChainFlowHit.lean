import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowWheel

/-! The first equality of the two clocks gives a divisibility test. The rear at that instant is the complementary residue, including zero for an exact multiple. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def ceiling (d i : Nat) := i/d+(if i%d=0 then 0 else 1)
def hit (d i : Nat) := i+ceiling d i

variable {d i r : Nat}

theorem range (h : 0<d) (i : Nat) : i≤d*ceiling d i ∧ d*ceiling d i<i+d := by
  have a := Nat.mod_add_div i d
  have b := Nat.mod_lt i h
  unfold ceiling
  split
  · rw [Nat.add_zero];omega
  rw [Nat.mul_succ];omega

theorem beforeHit (h : 0<d) (v : r<hit d i) : r<i+earned (constant d) 0 r := by
  have z := (wheelLaw d r).1
  rw [Nat.succ_mul] at z
  have a := range h i
  unfold hit at v
  by_cases e : earned (constant d) 0 r<ceiling d i
  · have b := Nat.mul_le_mul_left d (Nat.succ_le_of_lt e)
    rw [Nat.mul_succ] at b
    omega
  omega

theorem atHit (h : 0<d) (i : Nat) :
    earned (constant d) 0 (hit d i)=ceiling d i ∧
    state (constant d) 0 (hit d i)+i=d*ceiling d i := by
  have a := range h i
  have z := wheelLaw d (hit d i)
  have t : hit d i=i+ceiling d i := rfl
  have b : (d+1)*ceiling d i=d*ceiling d i+ceiling d i := Nat.succ_mul _ _
  have e : earned (constant d) 0 (hit d i)=ceiling d i := by
    rcases Nat.lt_trichotomy (earned (constant d) 0 (hit d i)) (ceiling d i) with u|u|u
    · have c := Nat.mul_le_mul_left (d+1) (Nat.succ_le_of_lt u)
      rw [Nat.mul_succ] at c
      omega
    · exact u
    have c := Nat.mul_le_mul_left (d+1) (Nat.succ_le_of_lt u)
    rw [Nat.mul_succ] at c
    omega
  rw [e] at z
  exact ⟨e,by omega⟩

theorem exactHit (h : 0<d) (i : Nat) : state (constant d) 0 (hit d i)=0 ↔ i%d=0 := by
  have e := (atHit h i).2
  have m := Nat.mod_add_div i d
  have v := Nat.mod_lt i h
  unfold ceiling at e
  split at e
  · rw [Nat.add_zero] at e;omega
  rw [Nat.mul_succ] at e;omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
