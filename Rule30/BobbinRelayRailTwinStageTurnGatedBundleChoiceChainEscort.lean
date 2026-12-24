import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTandemFixed

/-!
An independent clock probe. First low, then a single constant stride forever.
It has no access to the data probe until both occupy the same cell.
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

variable {M : Machine} {x : Row} {G d i k m : Nat}

def rate (G d : Nat) := scale G*(2*d)+d
def check (G d k : Nat) := beat G (2*d*k) (rate G d*k)
def launch (x : Row) (G d i : Nat) :=
  Charged.First (fun t => tap x (check G d t)) i
def guide (G d i m : Nat) := Flow.Paths.join (check G d i) (Spine.beam G m)

theorem clock (h : Room M G) (f : repeatable x M G i) (l : k≤i) :
    tap x (check G M.d k)=(k != i) := by
  have le := Nat.mul_le_mul_left M.d l
  rw [check,rate,Nat.add_mul,Nat.mul_assoc (scale G),←Tandem.shape,
    Tandem.threshold h f (by omega) (by rw [Tandem.cycle,Nat.add_mul];omega)]
  apply Bool.eq_iff_iff.mpr
  rw [Tandem.cycle,Nat.add_mul]
  simp only [bne_iff_ne]
  constructor
  · intro e a
    subst i
    omega
  intro e a
  exact e (Nat.eq_of_mul_eq_mul_left M.pos (by omega))

theorem ready (h : Room M G) (f : repeatable x M G i) : launch x G M.d k ↔ k=i :=
  Charged.earliest (fun _ l => clock h f l)

theorem motion (G d k m : Nat) :
    check G d 0=(0,0) ∧
    check G d (k+1)=Flow.Paths.join (check G d k) (beat G (2*d) (rate G d)) ∧
    guide G d k 0=check G d k ∧
    guide G d k (m+1)=Flow.Paths.join (guide G d k m) (Spine.beam G 1) := by
  refine ⟨by simp [check,beat,Tag.Return.Needle.stamp],?_,?_,?_⟩
  · rw [check,check,Balanced.sum,Nat.mul_succ,Nat.mul_succ]
  · simp [guide,Spine.beam,beat,Tag.Return.Needle.stamp,Flow.Paths.join]
  rw [guide,guide,check,Spine.beam,Spine.beam,Spine.beam,Balanced.sum,Balanced.sum,
    Balanced.sum,Nat.mul_succ,Nat.mul_one,Nat.add_assoc,Nat.add_assoc]

theorem localMotion (G d : Nat) :
    localStep (beat G (2*d) (rate G d)) ∧ localStep (Spine.beam G 1) :=
  ⟨Balanced.localBeat ..,Balanced.localBeat ..⟩

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
