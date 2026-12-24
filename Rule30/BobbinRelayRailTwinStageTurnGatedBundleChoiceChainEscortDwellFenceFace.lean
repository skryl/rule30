import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellExample
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasCone

/-! An unspent earlier frame protects an expanding half-line on the common return. All coordinates refer to the original trajectory. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace Chain.Escort.Dwell.Fence
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point)

variable {M : Machine} {x : Row} {d i j w m r k : Nat}

def prior (d i j w m k : Nat) := frames d i j w m-k
def fee (d i j w m k : Nat) := cost d i j w m+24672*k

theorem paid (d i j w m k : Nat) (e : 12343*k≤m) :
    fee d i j w m k ≤ 14*prior d i j w m k + charge d*i := by
  have a := balance d i j w m
  unfold fee prior
  unfold frames at *
  omega

theorem protect (d i j w m k : Nat) (e : 12343*k≤m) (x : Row) (z : Nat) :
    Flow.Relay.move x (place d i j w m) (407+↑(543348*k:Nat)-↑z)=
    Flow.Relay.move x (beat 3 (prior d i j w m k) (fee d i j w m k)) (407-↑z) := by
  rw [place,Spine.formula,Spine.formula,Flow.Relay.move,Flow.Relay.move]
  dsimp only [Flow.view,prior,fee]
  have a : k≤frames d i j w m := by unfold frames;omega
  congr 1 <;> omega

theorem stock (f : ready x M i) (j w m k : Nat) (e : 12343*k≤m) (z : Nat) :
    Flow.Relay.move x (place M.d i j w m) (407+↑(543348*k:Nat)-↑z)=
      Flow.film (Trigger.bank 3 (Flow.after (tape M) (prior M.d i j w m k))) 0 z := by
  rw [protect _ _ _ _ _ _ e]
  exact Trigger.literal (active f _ (paid _ _ _ _ _ _ e)) z

theorem repeatAt (M : Machine) (n : Nat) :
    Flow.after (tape M) (n+charge M.d)=Flow.after (tape M) n := by
  funext z
  have h := congrFun (repeated M) (z+n)
  simpa only [Flow.after,Nat.add_assoc] using h

theorem same (f : ready x M i) (j w m k : Nat) (e : 12343*k≤m) :
    ∀z : Int,z≤407+↑(543348*k:Nat) →
      Flow.Relay.move x (place M.d i j w m) z=
      Flow.Relay.move x (place M.d i j w (m+charge M.d)) z := by
  intro z p
  have u := stock f j w m k e (407+↑(543348*k:Nat)-z).toNat
  have v := stock f j w (m+charge M.d) k (by omega) (407+↑(543348*k:Nat)-z).toNat
  rw [show prior M.d i j w (m+charge M.d) k=prior M.d i j w m k + charge M.d by
    unfold prior frames;omega,repeatAt] at v
  rw [show (407:Int)+↑(543348*k:Nat)-↑(407+↑(543348*k:Nat)-z).toNat=z by omega] at u v
  exact u.trans v.symm

end Chain.Escort.Dwell.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
