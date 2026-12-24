import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateField

/-! A local phase carried only at the moving edge. All input sizes have
the same constant states away from this single cell. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def height (a t : Nat) : Int :=
  543348*(15*(a : Int)+31665) - 370290*46414 - 173058*t + 370289

abbrev Phase := Fin 370290
def rem (a t : Nat) : Phase :=
  ⟨(height a t % 370290).toNat,by omega⟩

def slip (r : Phase) := decide (r.val<173058)
def back (r : Phase) : Phase :=
  ⟨(r.val+197232)%370290,Nat.mod_lt _ (by decide)⟩

theorem coordinate (a t : Nat) : edge a t=408+height a t/370290 := rfl

theorem drift (a t : Nat) :
    edge a (t+1) = if slip (rem a t) then edge a t-1 else edge a t := by
  have eq : height a (t+1) = height a t - 173058 := by unfold height;omega
  rw [coordinate,coordinate,eq]
  unfold slip
  split <;> rename_i h <;> rw [decide_eq_true_eq] at h <;> dsimp only [rem] at h <;> omega

theorem clock (a t : Nat) : rem a (t+1)=back (rem a t) := by
  apply Fin.ext
  simp only [rem,back,height]
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
