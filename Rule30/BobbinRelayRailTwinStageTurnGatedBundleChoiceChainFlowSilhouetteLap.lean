import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteRay

/-! Whenever the preset and rear reset, the entire motion restarts with a fixed translation. The construction is uniform in the initial front. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Silhouette

open Paths (Point tap)

variable {u : Program} {j k r : Nat}

structure Lap (u : Program) (j k : Nat) : Prop where
  nonempty : 0<k
  stock : after u k=u
  initial : state u j k=j

theorem Lap.slot (h : Lap u j k) (r : Nat) : u (k+r)=u r := by
  rw [Nat.add_comm]
  exact congrFun h.stock r

theorem Lap.schedule (h : Lap u j k) (r : Nat) :
    state u j (k+r)=state u j r ∧ elapsed u (k+r)=elapsed u k+elapsed u r ∧
    earned u j (k+r)=earned u j k+earned u j r ∧
    distance u (k+r)=distance u k+distance u r := by
  induction r with
  | zero =>
    simp only [Nat.add_zero,h.initial,state,elapsed,earned,distance,and_self]
  | succ r ih =>
    obtain ⟨a,b,c,d⟩ := ih
    rw [←Nat.add_assoc,state,state,elapsed,elapsed,earned,earned,distance,distance,
      a,b,c,d,h.slot]
    simp only [credit,Nat.add_assoc,and_self]

theorem Lap.dates (h : Lap u j k) (r : Nat) :
    hitTime u j (k+r)=hitTime u j k+hitTime u j r := by
  obtain ⟨_,a,b,_⟩ := h.schedule r
  unfold hitTime
  omega

theorem Lap.delay (h : Lap u j k) : 0<hitTime u j k := by
  have := h.nonempty
  have := (times u k).1
  unfold hitTime
  omega

theorem Lap.track (h : Lap u j k) (t : Nat) :
    ray u j (hitTime u j k+t)=distance u k+ray u j t := by
  let a := index u j t
  have w := bracket u j t
  have v : index u j (hitTime u j k+t)=k+a := by
    apply unique
    · rw [h.dates];exact Nat.add_le_add_left w.1 _
    rw [Nat.add_assoc,h.dates]
    exact Nat.add_lt_add_left w.2 _
  dsimp only [ray]
  obtain ⟨l,_,_,e⟩ := h.schedule a
  rw [v,h.dates,h.slot,l,e,Nat.add_sub_add_left,Nat.add_assoc]

theorem Lap.multiple (h : Lap u j k) (n t : Nat) :
    ray u j (n*hitTime u j k+t)=n*distance u k+ray u j t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm _ (hitTime u j k),Nat.add_assoc,h.track,ih,Nat.succ_mul]
    omega

end Silhouette

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
