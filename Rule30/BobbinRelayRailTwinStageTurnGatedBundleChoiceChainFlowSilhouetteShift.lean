import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteAdapter

/-! A translated origin after any reset and any supported number of pulse delays gives the same comparison field at the new front. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Silhouette

open Paths (Point tap)

variable {u : Program} {j k i r a z : Nat}

theorem offset (h : Lap u j k) (i : Nat) :
    startTime u j k i+15*i=15*i*hitTime u j k := by
  have := h.delay
  rw [startTime,←Nat.mul_succ,show (hitTime u j k-1).succ=hitTime u j k by omega]

theorem translated (h : Lap u j k) (g : Lap u j r) (e : z+a=i+earned u j r)
    (t : Nat) :
    tip u j k i (elapsed u r+15*z+t)=↑(distance u r)+tip u j k a t := by
  have b := offset h i
  have c := offset h a
  have l : 15*a*hitTime u j k+(startTime u j k i+(elapsed u r+15*z+t))=
      15*i*hitTime u j k+(hitTime u j r+(startTime u j k a+t)) := by
    have hr : hitTime u j r=elapsed u r+15*earned u j r := rfl
    omega
  have q := congrArg (ray u j) l
  rw [h.multiple,h.multiple,g.track] at q
  unfold tip
  omega

theorem restored (h : Lap u j k) (g : Lap u j r) (e : z+a=i+earned u j r)
    (p : Point) :
    bit u j k i (Paths.join (elapsed u r+15*z,distance u r) p)=bit u j k a p := by
  apply Bool.eq_iff_iff.mpr
  dsimp only [bit,Paths.join]
  rw [decide_eq_true_eq,decide_eq_true_eq,translated h g e]
  omega

end Silhouette

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
