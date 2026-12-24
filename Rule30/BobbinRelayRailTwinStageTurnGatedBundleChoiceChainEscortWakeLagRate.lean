import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagPair

/-! The first gap is proportional to the input. Every later increase is proportional to the newly computed register. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Chain.Escort.Wake.Lag
open Two.Residue (Machine)
open Balanced (Room Active)

open Flow.Paths (Point)
variable {M : Machine} {x : Row} {G i j k : Nat} {p : Point}

def loss (G d : Nat) := (78*G+22)*d
def base (G d : Nat) := (156*G+22)*d
def pitch (G d : Nat) := 3*loss G d

theorem rates (h : Room M G) :
    0<base G M.d ∧ base G M.d≤pitch G M.d ∧
    400*pitch G M.d<duration G M.d := by
  have p := Balanced.positive h
  have b : 156*G+22≤3*(78*G+22) := by omega
  have c : 400*(3*(78*G+22))<15*Tandem.cycle G := by
    unfold Tandem.cycle Tandem.cost Balanced.scale
    omega
  unfold base pitch loss duration
  rw [←Nat.mul_assoc 3,←Nat.mul_assoc 400,←Nat.mul_assoc 15]
  exact ⟨Nat.mul_pos (by omega) M.pos,Nat.mul_le_mul_right M.d b,
    Nat.mul_lt_mul_of_pos_right c M.pos⟩

theorem scale (h : Room M G) :
    length G M.d = 22*(Tandem.cycle G*M.d)+loss G M.d := by
  have p := Balanced.positive h
  have b : 181116*G = 22*Tandem.cycle G+(78*G+22) := by
    unfold Tandem.cycle Tandem.cost Balanced.scale;omega
  rw [length,loss,b,Nat.add_mul,Nat.mul_assoc 22]

theorem before (h : Room M G) (i : Nat) :
    Span (bell (0,0) G M.d i) (base G M.d*i) := by
  have r := scale h
  rw [bell,checkPoint]
  refine ⟨M.d*i+Tandem.cycle G*M.d*(2*i),?_,?_⟩
  · simp only [Flow.Paths.join,Nat.zero_add,(frame ..).1,duration]
    rw [Nat.mul_add 15,Nat.mul_assoc 15]
  simp only [Flow.Paths.join,Nat.zero_add,(frame ..).2]
  have u : 2*loss G M.d=22*M.d+base G M.d := by
    rw [loss,base,←Nat.mul_assoc 2,←Nat.add_mul]
    exact congrArg (·*M.d) (by omega)
  rw [r,Nat.add_mul,Nat.mul_assoc 22,Nat.mul_left_comm (loss G M.d) 2,
    ←Nat.mul_assoc 2 (loss G M.d),u,Nat.add_mul (22*M.d),Nat.mul_add 22]
  rw [Nat.mul_assoc 22 M.d];omega

theorem jump (h : Room M G) (j : Nat) :
    Span (axis G M.d 0 (3*j)) (pitch G M.d*j) := by
  refine ⟨Tandem.cycle G*M.d*(3*j),?_,?_⟩
  · simp only [(frame ..).1,Nat.mul_zero,Nat.zero_add,duration,Nat.mul_assoc]
  rw [(frame ..).2,scale h,Nat.add_mul,Nat.mul_assoc 22,
    Nat.mul_left_comm (loss G M.d) 3,pitch,Nat.mul_assoc 3]

end Chain.Escort.Wake.Lag

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
