import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDispatchWire

/-!
For the fixed interpreter, one of six straight wire lattices has one low
and none of the others has any. This tests the initial instruction.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Dispatch
open Two.Residue (Machine)
open Balanced (Room bank scale beat sampleStage linePort bounded wire channels)

open Rule30.DoubleRelay.Bobbin

variable {m : Nat}

theorem width (M : Machine) : 2≤Charged.scale M.d := by unfold Charged.scale;omega

theorem oneEvent (u : Two.Ray.Table m) (i : Nat) :
    let M := Two.Residue.compile u
    let G := Charged.scale M.d
    ∃l∈channels m,∀k,∀b∈channels m, triggered (start M G i) G k b ↔ k=i ∧ b=l :=
  ⟨_,Balanced.covers u i,fun k _ y =>
    unique (Balanced.spacious u) (width _) i k (Balanced.allBounded u y)⟩

theorem physicalStop (u : Two.Ray.Table m) (c : Two.Ray.State m) (k : Nat) :
    let M := Two.Residue.compile u
    let G := Charged.scale M.d
    let i := Two.Residue.encode c
    triggered (start M G i) G k none ↔ k=i ∧ Two.stopped u c := by
  dsimp only
  rw [stop (Balanced.spacious u) (width _),Two.Residue.test]

def installed (i : Nat) := start Charged.interpreterRows Charged.budget i

theorem fixed (i : Nat) :
    ∃l∈Balanced.panel,∀k,∀b∈Balanced.panel,
      triggered (installed i) Charged.budget k b ↔ k=i ∧ b=l := by
  rw [←Balanced.panelShape]
  exact oneEvent Universal.program i

theorem command (i k : Nat) :
    triggered (installed i) Charged.budget k none ↔ k=i ∧ Charged.interpreterRows.done i :=
  stop (Balanced.spacious Universal.program) (width _) i k

end Dispatch

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
