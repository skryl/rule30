import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasDeadline
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasGap

/-! No finite-state observer of this region can select the genuine starts, even on one fixed nonhalting counter input. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
open RingScan Carry Shadow.Control Counter Growth
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {x : Row} {G i j k : Nat} {p q : Point}

theorem isolated (h : Room M G) (g : Growing M) (v : 2≤G) (l : ¬Halts M.next M.done i)
    (r n : Nat) :
    ∃k,r≤k ∧ actual (rowAt M G i) G M.d k ∧
      ∀j,k<j → j≤k+n → ¬actual (rowAt M G i) G M.d j := by
  let t := M.d*n+r
  let k := argument M i t-i
  have wt : t=M.d*n+r := rfl
  have b := grows g l t
  have e : i+k=argument M i t := Nat.add_sub_of_le (by omega)
  have a : argument M i t+n<argument M i (t+1) := by
    have z : M.d*n≤argument M i t := by omega
    have q := (gainAt g l t).2
    have w : M.d*(argument M i t+n)<M.d*argument M i (t+1) := by rw [Nat.mul_add];omega
    exact Nat.lt_of_mul_lt_mul_left w
  refine ⟨k,by omega,(origins h g v l).mpr ⟨t,e⟩,?_⟩
  intro j u w p
  obtain ⟨s,y⟩ := (origins h g v l).mp p
  by_cases o : s≤t
  · have := monotone g l o
    omega
  have := monotone g l (show t+1≤s by omega)
  omega

theorem noSelector (h : Room M G) (g : Growing M) (v : 2≤G) (l : ¬Halts M.next M.done i)
    (r n : Nat) (s : Sensor n (Packet G M.d)) :
    ¬∀k, s.hit (packet (rowAt M G i) G M.d r) k ↔ actual (rowAt M G i) G M.d k := by
  intro e
  obtain ⟨k,b,u,w⟩ := isolated h g v l (settle G M.d r+n) n
  obtain ⟨j,a,t,q⟩ := following h i s b ((e k).mpr u)
  exact w j a t ((e j).mp q)

theorem fixed (r n : Nat) (s : Sensor n (Packet fixedWidth program.d)) :
    let x := installed infiniteCode
    ¬∀k, s.hit (packet x fixedWidth program.d r) k ↔ actual x fixedWidth program.d k := by
  have h : Room program fixedWidth := room Rule30.DoubleRelay.Bobbin.Universal.program
  have g : Growing program := growing Rule30.DoubleRelay.Bobbin.Universal.program
  have v : 2≤fixedWidth := Nat.le_add_left _ _
  have e := execute h g v (entry infiniteCode)
  exact noSelector h g v (fun t => forever (e.mpr t)) r n s

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
