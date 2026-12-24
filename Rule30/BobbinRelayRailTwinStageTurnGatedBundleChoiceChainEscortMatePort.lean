import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateRepeat

/-!
A physical port exposes the stop bit, the current program, and an unbounded count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Mate
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Two.Ray (Table)
open Dwell (Supported)

variable {M : Machine} {j b : Nat} {x : Row}

def Port (x : Row) (M : Machine) (j : Nat) :=
  Trigger.Active x 3 (Flow.after (tape M) (pitch M.d*j)) (load M.d*j)

theorem active (f : Port x M j) (r : Nat) (e : b≤14*r+load M.d*j) :
    Trigger.Active (Flow.Relay.move x (beat 3 r b)) 3 (Flow.after (tape M) (pitch M.d*j+r))
      (14*r+load M.d*j-b) := by
  have u : Trigger.Fits 3 (Flow.after (tape M) (pitch M.d*j)) := fun _ => fits M _
  have g : Flow.after (Flow.after (tape M) (pitch M.d*j)) r=Flow.after (tape M) (pitch M.d*j+r) := by
    funext k
    rw [Flow.after,Flow.after,Flow.after,show k+r+pitch M.d*j=k+(pitch M.d*j+r) by omega]
  rw [←Tandem.shape,←g]
  apply Trigger.fresh u f (Nat.le_add_right _ _)
  rw [Tandem.cycle,Nat.add_mul,show scale 3=14 by decide]
  omega

theorem lamp (f : Port x M j) (r : Nat) (e : b≤14*r+load M.d*j) :
    tap x (Flow.Paths.join (beat 3 r b) Dwell.pin)=(1==tape M (pitch M.d*j+r)) := by
  have u : Trigger.Fits 3 (Flow.after (tape M) (pitch M.d*j+r)) := fun _ => fits M _
  rw [←Balanced.absolute]
  have q := Trigger.literal (active f r e) (Trigger.station 1)
  rw [Trigger.pin u (by decide),Flow.after,Nat.zero_add] at q
  change Flow.Relay.move _ _ (408-↑(45410:Nat))=_
  rw [show (408:Int)-↑(45410:Nat)=407-↑(Trigger.station 1) by rfl]
  exact q

theorem status (f : Port x M j) : tap x Dwell.pin=true ↔ M.done j := by
  have t := lamp (b:=0) f 0 (Nat.zero_le _)
  rw [firstRead (by decide),pattern,if_pos rfl] at t
  change tap x Dwell.pin=_ at t
  rw [t,beq_iff_eq,Trigger.zero]

theorem guard (f : Port x M j) (r : Nat) (e : b≤14*r+load M.d*j) :
    GuardRun.guard x (Flow.Paths.join (beat 3 r b) GuardRun.gate)=(true,true) ↔
    b<14*r+load M.d*j := by
  have u : Trigger.Fits 3 (Flow.after (tape M) (pitch M.d*j+r)) := fun _ => fits M _
  have t : Flow.after (tape M) (pitch M.d*j+r) 0≤1 := by have := u 0;omega
  rw [←GuardRun.raw,GuardRun.contact u (active f r e) t]
  split
  · simp;omega
  simp;omega

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
