import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedTrack

/-!
Contact on the payment ray. The chase consumes only the bounded
opcode distance. The initial and recurring translations are local.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Charged.Dual (identical)
open Tag.Return.Needle (stamp entry slab)
open Flow.Paths (Point localStep)

variable {G d k m t a j : Nat}

def origin (G d : Nat) := Flow.Paths.join (entry G 2 (offset G d)) delay
def arc (G d j : Nat) := Flow.Paths.join (stamp G 2 (offset G d-j)) delay
def marker (G d a m : Nat) := Flow.Paths.join (lead G d a m) (origin G d)
def chase (G d a k t : Nat) := Flow.Paths.join (tail G d a k t) (origin G d)

theorem localLaunch (G d j : Nat) :
    localStep (slab G) ∧ localStep (origin G d) ∧ localStep (arc G d j) := by
  dsimp only [localStep,origin,arc,delay,entry,slab,stamp,Flow.Paths.join]
  omega

theorem launched (l : d≤G) (u : j≤G) (a k : Nat) :
    marker G d a 0=origin G d ∧
    chase G d a k 0=Flow.Paths.join (code G k j) (arc G d j) := by
  rw [marker,chase,(start G d a k).1,(start G d a k).2]
  dsimp only [gate,code,beat,arc,origin,entry,stamp,Flow.Paths.join,offset]
  constructor <;> apply Prod.ext <;> dsimp <;> omega

theorem follow (G d a k t : Nat) :
    marker G d a (t+1)=Flow.Paths.join (marker G d a t) (beat G (pitch d) (slope G d a)) ∧
    chase G d a k (t+1)=Flow.Paths.join (chase G d a k t) (beat G d (speed G d a)) := by
  unfold marker chase
  rw [(steps G d a t k).1,(steps G d a t k).2]
  exact ⟨Charged.Dual.shift ..,Charged.Dual.shift ..⟩

theorem contact (g : 0<G) (p : 0<d) (u : a≤G) :
    chase G d a k t=marker G d a m ↔ k=m ∧ k=t := by
  rw [chase,marker,identical,cross g p u]

theorem located (G d a k n : Nat) :
    payAt G d a k n=Flow.Paths.join (marker G d a k) (beat G 0 (d*n)) := by
  dsimp only [payAt,marker,origin,lead,beat,entry,stamp,Flow.Paths.join,date]
  rw [Nat.mul_add G]
  apply Prod.ext <;> dsimp <;> omega

open Charged.Dual.Collision (far strike)

theorem underway (G d a k n : Nat) :
    let q := payAt G d a k n
    far (payAt G d a k 0)=Flow.Paths.join (marker G d a k) (15,15) ∧
    strike q=Flow.Paths.join (far q) (1,0) ∧
    (0<d → far (payAt G d a k (n+1))=Flow.Paths.join (strike q) (15*d-1,0)) := by
  dsimp only
  rw [located,located,located,Nat.mul_succ d n]
  dsimp only [Charged.Dual.Collision.far,Charged.Dual.Collision.strike,
    beat,stamp,Flow.Paths.join]
  refine ⟨?_,?_,fun p => ?_⟩ <;> apply Prod.ext <;> dsimp <;> omega

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
