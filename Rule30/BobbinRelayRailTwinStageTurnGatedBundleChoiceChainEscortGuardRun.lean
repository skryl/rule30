import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerFixed

/-!
A local collision on adjacent sites. On a status frame both samples are high until the front empties. Exactly then the occupied plate selects which site goes low.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.GuardRun
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

open Charged.Dual.Collision (slotAt near far pairAt)

variable {u : Flow.Program} {G i k : Nat} {x : Row}

def guard (x : Row) (p : Point) :=
  (tap x p,tap x (Flow.Paths.join p (0,1)))

def gate : Point := (31665,46413)
def localGate : Point := (31665,22799)

theorem contact (h : Trigger.Fits G u) (f : Trigger.Active x G u i) (v : u 0≤1) :
    guard x gate=if i=0 then ((u 0==0),(u 0==1)) else (true,true) := by
  have t := h 0
  obtain ⟨a,b,c⟩ := Trigger.atRank (Trigger.complete h 0) (Trigger.start h 0) 2 (by omega)
  simp only [Balanced.base,Nat.mul_zero,Nat.zero_add] at a b c
  have e : Flow.state (Trigger.bank G u) 0 2=u 0 ∧
      Flow.earned (Trigger.bank G u) 0 2=1+u 0 ∧
      Tag.Return.fuel (Trigger.bank G u) 2=1 := by
    rw [a,b,c,Trigger.rear,Trigger.earned,Trigger.used]
    rcases (show u 0=0 ∨ u 0=1 by omega) with z|z <;> rw [z] <;> decide
  have w : slotAt (Trigger.bank G u) 2 2=(31650,46399) := by
    rw [slotAt,(Tag.Return.motion ..).1,(Tag.Return.motion ..).2,e.2.2]
  have y : credit (i+Flow.earned (Trigger.bank G u) 0 2)
      (Flow.state (Trigger.bank G u) 0 2)=i+2 := by
    rw [e.1,e.2.1,credit]
    rcases (show u 0=0 ∨ u 0=1 by omega) with z|z <;> rw [z] <;> simp <;> omega
  obtain ⟨b₀,n,B,p,rfl⟩ := f
  obtain ⟨m,r⟩ := (pairAt (k:=2) p (Trigger.bank G u) 2 (by rw [y];omega)).2
  rw [w,y,e.1] at m r
  change (tap _ (near (31650,46399)),tap _ (far (31650,46399)))=_
  rw [m,r]
  by_cases z : i=0
  · subst i
    rcases (show u 0=0 ∨ u 0=1 by omega) with z|z <;> rw [z] <;> decide
  simp [z,beq_eq_false_iff_ne.mpr (show 2≠i+2 by omega)]

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
