import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellTape

/-!
A guard attached to the front and a raw high at a fixed offset within the bank.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Dwell
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

open GuardRun (guard)
variable {M : Machine} {i t b : Nat} {x : Row}

def ready (x : Row) (M : Machine) (i : Nat) := Trigger.Active x 3 (tape M) (charge M.d*i)
def pin : Point := (0,45410)

theorem active (f : ready x M i) (r : Nat) (e : b≤14*r+charge M.d*i) :
    Trigger.Active (Flow.Relay.move x (beat 3 r b)) 3 (Flow.after (tape M) r)
      (14*r+charge M.d*i-b) := by
  rw [←Tandem.shape]
  apply Trigger.fresh (fits M) f (Nat.le_add_right _ _)
  rw [Tandem.cycle,Nat.add_mul,show scale 3=14 by decide]
  omega

theorem lamp (f : ready x M i) (r : Nat) (e : b≤14*r+charge M.d*i) :
    tap x (Flow.Paths.join (beat 3 r b) pin)=(1==tape M r) := by
  have u : Trigger.Fits 3 (Flow.after (tape M) r) := fun _ => fits M _
  rw [←Balanced.absolute]
  have q := Trigger.literal (active f r e) (Trigger.station 1)
  rw [Trigger.pin u (by decide),Flow.after,Nat.zero_add] at q
  change Flow.Relay.move _ _ (408-↑(45410:Nat))=_
  rw [show (408:Int)-↑(45410:Nat)=407-↑(Trigger.station 1) by rfl]
  exact q

theorem pair (f : ready x M i) (r : Nat) (e : b≤14*r+charge M.d*i) :
    guard x (Flow.Paths.join (beat 3 r b) GuardRun.gate)=
      if b=14*r+charge M.d*i then ((tape M r==0),(tape M r==1)) else (true,true) := by
  have a : Trigger.Fits 3 (Flow.after (tape M) r) := fun _ => fits M _
  have h : Flow.after (tape M) r 0≤1 := by have := a 0;omega
  rw [←GuardRun.raw,GuardRun.contact a (active f r e) h,Flow.after,Nat.zero_add]
  by_cases y : b=14*r+charge M.d*i
  · rw [if_pos y,if_pos (by omega)]
  rw [if_neg y,if_neg (by omega)]

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
