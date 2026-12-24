import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJunctionLoop

/-!
The fixed two-counter interpreter with a single meeting per simulated
residue transition. Two finite-patch encodings use the same western table.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Junction
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded channels weight payment)
open Flow.Paths (Point tap localStep)

open Rule30.DoubleRelay.Bobbin

variable {m i : Nat} {x : Row} {b : Bool}

theorem six (u : Two.Ray.Table m) (c : Two.Ray.State m)
    (f : Live x (Two.Residue.compile u) (Charged.scale (Two.Residue.compile u).d)
      (Two.Residue.encode c) b) :
    detects (channels m) x (Charged.scale (Two.Residue.compile u).d)
      (Two.Residue.compile u).d b ↔ Halts (Two.step u) (Two.stopped u) c :=
  (equivalent (Balanced.spacious u) (Dispatch.width _) f (Balanced.compiled u)).trans
    (Two.Residue.equivalent u c).symm

def panel (x : Row) (b : Bool) :=
  detects Balanced.panel x Charged.budget Charged.radix b

theorem fixed (z : Nat)
    (f : Live x Charged.interpreterRows Charged.budget (Charged.encoded z) b) :
    panel x b ↔ Halts (Two.step Universal.program)
      (Two.stopped Universal.program) ⟨Universal.entry,z,0⟩ := by
  rw [panel,←Balanced.panelShape]
  exact six Universal.program _ f

def direct (z : Nat) := Dispatch.installed (Charged.encoded z)
def loaded (z : Nat) := Balanced.inputRow Charged.interpreterRows Charged.budget
  (Charged.radix*Charged.encoded z)

theorem correct (p : Two.CM.Table) (s : Two.CM.State) :
    panel (direct (Charged.instanceCode p s)) true ↔ Two.CM.Terminates p s := by
  have y : Live (direct (Charged.instanceCode p s)) Charged.interpreterRows Charged.budget
      (Charged.encoded (Charged.instanceCode p s)) true := rfl
  exact (fixed _ y).trans ((Balanced.interpreter _).symm.trans (Balanced.correct p s))

theorem periodic (p : Two.CM.Table) (s : Two.CM.State) :
    panel (loaded (Charged.instanceCode p s)) false ↔ Two.CM.Terminates p s := by
  have y : Live (loaded (Charged.instanceCode p s)) Charged.interpreterRows Charged.budget
      (Charged.encoded (Charged.instanceCode p s)) false :=
    Balanced.loadedRow Charged.interpreterRows Charged.budget _
  exact (fixed _ y).trans ((Balanced.interpreter _).symm.trans (Balanced.correct p s))

end Junction

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
