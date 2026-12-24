import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowDivision

/-! Synchronization after a hit uses twice the elapsed stage count to the first high plus one clock period. No quotient is used to choose either the new stage or the extra pulse delay. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def returnAt (d r z : Nat) := 2*(r+z)+(d+1)
def extra (r z : Nat) := r+1+(if z=0 then 0 else 1)

theorem whole (d k : Nat) :
    state (constant d) 0 ((d+1)*k)=0 ∧ earned (constant d) 0 ((d+1)*k)=k := by
  have v := wheelLaw d ((d+1)*k)
  have w : earned (constant d) 0 ((d+1)*k)=k := by
    rcases Nat.lt_trichotomy (earned (constant d) 0 ((d+1)*k)) k with g|g|g
    · have h := Nat.mul_le_mul_left (d+1) (Nat.succ_le_of_lt g)
      rw [Nat.mul_succ] at h
      omega
    · exact g
    have h := Nat.mul_le_mul_left (d+1) (Nat.succ_le_of_lt g)
    rw [Nat.mul_succ] at h
    omega
  rw [w] at v
  exact ⟨by omega,w⟩

theorem boundary {d : Nat} (h : 0<d) (i : Nat) :
    hit d i+complement d i=(d+1)*ceiling d i := by
  have v := (atHit h i).2
  rw [(phaseAt h i).1] at v
  rw [hit,Nat.succ_mul];omega

theorem offset {d : Nat} (h : 0<d) (i : Nat) :
    extra (hit d i) (complement d i)+i/d=i+(2*ceiling d i+1) := by
  have e : complement d i=0 ↔ i%d=0 := by rw [←(phaseAt h i).1,exactHit h i]
  simp only [extra,hit,ceiling,e];omega

theorem synchronized {d : Nat} (h : 0<d) (i : Nat) :
    let r := hit d i
    let z := complement d i
    let s := returnAt d r z
    state (constant d) 0 s=0 ∧ extra r z+i/d=i+earned (constant d) 0 s := by
  have t : returnAt d (hit d i) (complement d i)=(d+1)*(2*ceiling d i+1) := by
    rw [returnAt,boundary h i,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm 2]
  dsimp only
  rw [t,(whole _ _).2]
  exact ⟨(whole _ _).1,offset h i⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
