import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldObserver

/-! The same physical reader on a single passive comparison medium.
Every accepted visit and every probe state agrees at its actual space-time point. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

variable {M : Machine} {x : Row} {k i : Nat} {p : Point}

theorem equalPasses (f : Port x M i) (g : Supported M) (e : i%M.d=0) :
    Pass M.d (tap x) k p ↔ Pass M.d (look (weave M (load M.d*i) 0)) k p := by
  rw [sees,direct,passive]
  exact sameVisits f g e

theorem equalTraces (f : Port x M i) (g : Supported M) (e : i%M.d=0)
    (v : Pass M.d (tap x) k p) (s : Bool) (n : Nat) :
    let a := tap x
    let b := look (weave M (load M.d*i) 0)
    let u := iterateSource (move M.d a s) (launch p) n
    let w := iterateSource (move M.d b s) (launch p) n
    a p=b p ∧ u=w ∧ senseBit a u=senseBit b w := by
  have r := (direct x _).mp v
  rw [sees]
  exact ⟨visitBit f g e r,travels f e s _ (gate (reach f g r)) n⟩

def initial (z : Nat) : Line :=
  weave Launch.program (load Launch.program.d*Launch.input z) 0

theorem same (z : Nat) :
    alarm Launch.program.d (tap (install z)) ↔
      alarm Launch.program.d (look (initial z)) := by
  rw [real,initial,replica]
  exact program z

theorem termination (p : Two.CM.Table) (s : Two.CM.State) :
    alarm Launch.program.d (look (initial (Charged.instanceCode p s))) ↔
      Two.CM.Terminates p s := by
  rw [←same,real]
  exact Mate.detector p s

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
