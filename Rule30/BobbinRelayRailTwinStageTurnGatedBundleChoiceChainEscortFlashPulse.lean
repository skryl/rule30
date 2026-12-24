import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlash

/-!
One test reads 11 while the excess is positive and resolves the stored bit at zero.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Flash
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

open GuardRun (guard)
variable {x : Row} {M : Machine} {i r n t : Nat}

def load (x : Row) (M : Machine) (i : Nat) := Trigger.Active x 3 (tape M) i

def wall (r t : Nat) := beat 3 r (14*r+t)
def atGate (r t : Nat) := Flow.Paths.join (wall r t) GuardRun.gate
def probe (p : Point) (k : Nat) := Flow.Paths.join p (wall k 0)

theorem add (r t v u : Nat) :
    Flow.Paths.join (wall r t) (wall v u)=wall (r+v) (t+u) := by
  rw [wall,wall,wall,Balanced.sum]
  congr 1;omega

theorem probeAt (r t k : Nat) : probe (atGate r t) k=atGate (r+k) t := by
  rw [probe,atGate,atGate,show wall (r+k) t=Flow.Paths.join (wall r t) (wall k 0)
    from (add r t k 0).symm]
  apply Prod.ext <;> dsimp only [Flow.Paths.join] <;> omega

theorem carried (f : load x M i) (e : t+n=i) (r : Nat) :
    Trigger.Active (Flow.Relay.move x (wall r t)) 3 (Flow.after (tape M) r) n := by
  rw [wall,←Tandem.shape]
  apply Trigger.fresh (fits M) f (Nat.le_add_right _ _)
  rw [Tandem.cycle,Nat.add_mul,show scale 3=14 by decide]
  omega

theorem pair (f : load x M i) (u : t≤i) (r : Nat) :
    let b := bit (Trigger.card M (r/54)) (r%54)
    guard x (atGate r t)=if t=i then (!b,b) else (true,true) := by
  have a : Trigger.Fits 3 (Flow.after (tape M) r) := fun k => fits M _
  have h : Flow.after (tape M) r 0≤1 := by have := a 0;omega
  dsimp only
  rw [atGate,←GuardRun.raw,GuardRun.contact a (carried f (t:=t) (n:=i-t) (by omega) _) h,
    Flow.after,Nat.zero_add,tape]
  by_cases y : t=i
  · rw [if_pos y,if_pos (by omega)]
    cases bit _ _ <;> decide
  rw [if_neg y,if_neg (by omega)]

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
