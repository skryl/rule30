import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchBlock

/-!
At the common launch point a single high is the literal opcode zero. Other opcodes are located by the first high of the direct slot.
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

variable {M : Machine} {x : Row} {G i r j k s v w n : Nat}

theorem direct (h : Room M G) (f : Live x M G i)
    (b : Balanced.Ready (bank M G) r v n)
    (a : Balanced.Slot (bank M G) r G (Balanced.direct G w)) (l : w<G)
    (m : j≤w)
    (e : Flow.distance (bank M G) r=Flow.distance (bank M G) (Balanced.base G i)+s)
    (p : wait (s+21796*j)≤horizon G) :
    headBit x (s+21796*j)=(j==w) := by
  have u := (Balanced.partialDirect b a j (by omega)).2.2
  rw [Tag.Return.cost,if_pos m,Nat.add_zero] at u
  have y : Flow.distance (bank M G) (r+j)=Flow.distance (bank M G) r+21796*j := by
    rw [(Tag.Return.motion ..).2,(Tag.Return.motion ..).2,u,b.2.2]
    omega
  have t := block (j:=0) (bank M G) (r+j) (s+21796*j) (a j (by omega)) (Nat.zero_le _)
  rw [y,e] at t
  rw [sample h f p,show 8698+(s+21796*j)+tag (s+21796*j)=
    s+(21796*j+(8698+1687*0+tag (s+21796*j))) by omega,←Nat.add_assoc,←Nat.add_assoc,t]
  by_cases q : j=w
  · rw [Balanced.direct,if_pos q,bne_iff_ne.mpr (by omega),beq_iff_eq.mpr q]
  rw [Balanced.direct,if_neg q,beq_eq_false_iff_ne.mpr q]
  rfl

def op (x : Row) (k : Nat) := headBit x (21796*k)
def weight (x : Row) (G k : Nat) := headBit x (45279*G+1687*k)
def pay (x : Row) (G k : Nat) := headBit x (90558*G+21796*k)

theorem opcode (h : Room M G) (f : Live x M G i) (m : j≤Charged.opcode M i) :
    op x j=(j==Charged.opcode M i) := by
  have l := (h.2 i).1
  have p := (duration (0+21796*j)).2.1
  have b := direct (s:=0) h f (Balanced.complete h i) (Balanced.opSlot h i) l m rfl
    (by unfold horizon;omega)
  simpa [op] using b

theorem test (h : Room M G) (f : Live x M G i) :
    x 408=true ↔ M.done i := by
  have a := opcode h f (Nat.zero_le _)
  rw [op,Nat.mul_zero,initial] at a
  rw [a,beq_iff_eq,Charged.opcode,Machine.done]
  cases M.lookup i <;> simp

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
