import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowReserve
import Rule30.DoubleRelayBobbinUniversal

/-! One fixed program of external probe motions and one common western period. Input to the existing 719-label interpreter carries the complete instance. The trajectories still require external contact. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

namespace Fixed

open Rule30.DoubleRelay.Bobbin

def policy := table (Reserve.program Universal.program)
def amount (x : Nat) :=
  code (Reserve.lift Universal.program ⟨Universal.entry,x,0⟩)
def rowAt (x : Nat) := machine policy.d (amount x)
def report (y : Row) := detects y policy

theorem radixEq : policy.d=4320 := by
  change Two.Residue.radix Universal.size=4320
  rw [Universal.size_eq]
  rfl

theorem load (x : Nat) : admits (rowAt x) policy.d (amount x) := starts ..

theorem identical (x z : Nat) :
    rowAt x (407-↑z)=film (constant 4320) 0 z := by
  rw [←radixEq]
  exact west ..

theorem exterior (x : Nat) :
    (∀z,rowAt x (407-↑(period 4320+z:Nat))=rowAt x (407-↑z)) ∧
    (∀z>↑(12186+2932*length (amount x):Nat),rowAt x z=false) := by
  rw [←radixEq]
  exact ⟨(shared policy.pos _).1,east _ _⟩

theorem interpreter (x : Nat) :
    report (rowAt x) ↔ Halts (Two.step Universal.program)
      (Two.stopped Universal.program) ⟨Universal.entry,x,0⟩ :=
  (equivalence (Reserve.proper Universal.program)
    (c:=Reserve.lift Universal.program ⟨Universal.entry,x,0⟩) (load x)).trans
    (Reserve.halting ..)

def input (p : Two.CM.Table) (s : Two.CM.State) :=
  Universal.number (Two.CM.program p) (Two.CM.start p s)

theorem correct (p : Two.CM.Table) (s : Two.CM.State) :
    report (rowAt (input p s)) ↔ Two.CM.Terminates p s := by
  rw [interpreter,input,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

end Fixed

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
