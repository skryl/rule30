import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJunctionBill

/-!
All taps are reachable in order within the light cone. After the third,
only constant strides and an equality of simultaneous positions are used.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Junction
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded channels weight payment)
open Flow.Paths (Point tap localStep)

open Tag.Return.Needle (stamp)

variable {G d A V z w a : Nat} {l : Option Nat}

def hop (p q : Point) := (q.1-p.1,q.2-p.2)
def link (p q : Point) :=
  localStep (hop p q) ∧ Flow.Paths.join p (hop p q)=q

theorem toReach (v : bounded G l) (u : 0<z) (b : z≤G) :
    localStep (Balanced.wire G l) ∧ link (Balanced.wire G l) (reach G z) := by
  cases l <;>
    dsimp only [link,hop,localStep,Flow.Paths.join,Balanced.wire,reach,bounded,Option.getD] at v ⊢ <;>
    refine ⟨by omega,by omega,?_⟩ <;> apply Prod.ext <;> dsimp <;> omega

theorem toSlot (u : 0<z) (b : z≤G) (y : w<G) :
    link (reach G z) (slot G z w) := by
  cases w <;>
    dsimp only [link,hop,reach,slot,outlet,encode,Balanced.wire,stamp,Flow.Paths.join,localStep] <;>
    constructor <;> first | omega | apply Prod.ext <;> dsimp <;> omega

theorem toLaunch (p : 0<d) (u : 0<z) (b : z≤G) (y : w<G) (V : Nat) :
    link (slot G z w) (beat G d V) := by
  have g := Nat.le_mul_of_pos_right G p
  cases w <;>
    dsimp only [link,hop,slot,outlet,encode,Balanced.wire,beat,stamp,Flow.Paths.join,localStep] <;>
    rw [Nat.mul_left_comm G 4 d] <;>
    constructor <;> first | omega | apply Prod.ext <;> dsimp <;> omega

theorem launched (G d A a V k : Nat) :
    lead G d A a V 0=beat G d V ∧
    chase G d A a V k 0=Flow.Paths.join (mark G A k) (beat G d V) :=
  ⟨Balanced.vanish ..,Balanced.vanish ..⟩

theorem onward (G d A a V k t : Nat) :
    lead G d A a V (t+1)=Flow.Paths.join (lead G d A a V t)
      (beat G (span d+1) (A+speed G d a)) ∧
    chase G d A a V k (t+1)=Flow.Paths.join (chase G d A a V k t)
      (beat G (span d) (speed G d a)) ∧
    mark G A (k+1)=Flow.Paths.join (mark G A k) (beat G 1 A) := by
  refine ⟨Balanced.stepsFrom ..,Balanced.stepsFrom ..,?_⟩
  rw [mark,mark,Nat.mul_succ,Balanced.sum]

end Junction

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
