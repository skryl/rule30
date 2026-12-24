import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeWalk

/-!
A bounded, periodic gait follows all aligned fronts on a single continuous path.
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

variable {M : Machine} {G d L T S : Nat}

def duration (G d : Nat) := 15*(Tandem.cycle G*d)
def length (G d : Nat) := 181116*G*d
def speed (G d : Nat) := length G d-duration G d

def lane (T S L t : Nat) : Int := 408+↑L-↑(S*t/T)

theorem frame (G d i k : Nat) :
    (axis G d i k).1=15*i+duration G d*k ∧ (axis G d i k).2=length G d*k := by
  dsimp only [axis,Tandem.point,duration,length]
  rw [Nat.mul_add,Nat.mul_assoc 15 (Tandem.cycle G*d),Nat.mul_assoc (Tandem.cycle G),
    Nat.mul_assoc (181116*G)]
  constructor <;> omega

theorem stride (h : Room M G) :
    0<duration G M.d ∧ speed G M.d≤duration G M.d ∧
      duration G M.d+speed G M.d=length G M.d := by
  have f := Balanced.positive h
  have a : 0<15*Tandem.cycle G ∧ 15*Tandem.cycle G≤181116*G ∧
      181116*G≤2*(15*Tandem.cycle G) := by unfold Tandem.cycle Tandem.cost scale;omega
  have u := Nat.mul_pos a.1 M.pos
  have v := Nat.mul_le_mul_right M.d a.2.1
  have w := Nat.mul_le_mul_right M.d a.2.2
  rw [Nat.mul_assoc 2] at w
  unfold speed duration length
  rw [←Nat.mul_assoc 15]
  omega

theorem path (p : 0<T) (l : S≤T) (L : Nat) : Walk (lane T S L) := by
  intro t
  have y := Tag.Return.Needle.grow p (show S*t≤S*(t+1) by rw [Nat.mul_succ];omega)
  have z := Tag.Return.Needle.grow p (show S*(t+1)≤S*t+T by rw [Nat.mul_succ];omega)
  rw [Nat.add_div_right _ p] at z
  rw [lane,lane]
  omega

theorem zero (T S L : Nat) : lane T S L 0=408+↑L := by simp [lane]

theorem transport (p : 0<T) (S L t k : Nat) :
    lane T S L (T*k+t)=lane T S L t-↑(S*k) := by
  rw [lane,lane,Nat.add_comm (T*k),Nat.mul_add S,Nat.mul_left_comm S T,
    Nat.add_mul_div_left _ _ p]
  omega

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
