import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateField

/-! The guard and pin measurements throughout the entire covered region
come from the same periodic track and the same half-line. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def pair (M : Machine) (a : Nat) (p : Point) :=
  (read M a p,read M a (Flow.Paths.join p (0,1)))

theorem near (a r b : Nat) :
    before a (Flow.Paths.join (beat 3 r b) GuardRun.gate) = decide (b<14*r+a) := by
  simp only [before,Flow.Paths.join,GuardRun.gate,Spine.formula]
  congr 1
  apply propext
  omega

theorem far (a r b : Nat) :
    before a (Flow.Paths.join (Flow.Paths.join (beat 3 r b) GuardRun.gate) (0,1))
      = decide (b<14*r+a) := by
  simp only [before,Flow.Paths.join,GuardRun.gate,Spine.formula]
  congr 1
  apply propext
  omega

theorem colors (M : Machine) (r : Nat) :
    texture M (543348*r+46413)=.shaded (tape M r==0) ∧
    texture M (543348*r+46413+1)=.shaded (tape M r==1) := by
  simp only [texture,show (543348*r+46413)/543348=r by omega,
    show (543348*r+46413)%543348=46413 by omega,
    show (543348*r+46413+1)/543348=r by omega,
    show (543348*r+46413+1)%543348=46414 by omega]
  simp

theorem pairValue (M : Machine) (a r b : Nat) :
    pair M a (Flow.Paths.join (beat 3 r b) GuardRun.gate)=
      if b<14*r+a then (true,true) else (tape M r==0,tape M r==1) := by
  rw [pair,read,read,near,far,Spine.formula]
  dsimp only [Flow.Paths.join,GuardRun.gate]
  rw [(colors M r).1,(colors M r).2]
  by_cases h : b < 14*r+a <;> simp [lit,h]

variable {M : Machine} {i r b : Nat} {x : Row}

theorem guardEq (f : Port x M i) (e : i%M.d=0) (h : b≤14*r+load M.d*i) :
    GuardRun.guard x (Flow.Paths.join (beat 3 r b) GuardRun.gate)=
      pair M (load M.d*i) (Flow.Paths.join (beat 3 r b) GuardRun.gate) := by
  have u : Trigger.Fits 3 (Flow.after (tape M) (pitch M.d*i+r)) := fun _ => fits M _
  have t : Flow.after (tape M) (pitch M.d*i+r) 0≤1 := by have := u 0;omega
  rw [←GuardRun.raw,GuardRun.contact u (active f r h) t,Flow.after,Nat.zero_add,phase M e,
    pairValue]
  split <;> split <;> first | rfl | omega

theorem pinEq (f : Port x M i) (e : i%M.d=0) (h : b≤14*r+load M.d*i) :
    tap x (Flow.Paths.join (beat 3 r b) Dwell.pin)=
      read M (load M.d*i) (Flow.Paths.join (beat 3 r b) Dwell.pin) := by
  rw [lamp f r h,lampValue,phase M e]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
