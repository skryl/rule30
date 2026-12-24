import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeWalk

/-! The same two probes recognize CM2 termination using a rigidly translating threshold field in place of Rule 30. Every visit matches, including the complete observed reports. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

namespace Edge

variable {M : Machine} {y : Row} {i n : Nat} {p : Point}

theorem samePositions (g : admits y M.d i) :
    Visit (tap y) M n p ↔ Visit (atPoint M.d i) M n p :=
  byRow.trans (byEdge g).symm

theorem sameDisplay (g : admits y M.d i) (e : Visit (tap y) M n p) :
    flashAt (movePoint (tap y) p) M.d ↔ flashAt (movePoint (atPoint M.d i) p) M.d := by
  have t := byRow.mp e
  rw [pointRead,flagDirect _ M.pos,advanceField g t]
  exact display M.pos (law g t).2

theorem interchangeable (g : admits y M.d i) :
    received (tap y) M ↔ received (atPoint M.d i) M := by
  constructor
  · rintro ⟨u,q,v,a⟩
    exact ⟨u,q,(samePositions g).mp v,(sameDisplay g v).mp a⟩
  rintro ⟨u,q,v,a⟩
  have t := (samePositions g).mpr v
  exact ⟨u,q,t,(sameDisplay g t).mpr a⟩

theorem everyReport (g : admits y M.d i) (e : Visit (tap y) M n p) (r z : Nat) :
    query (movePoint (tap y) p) M.d r z ↔
    query (movePoint (atPoint M.d i) p) M.d r z := by
  have t := byRow.mp e
  rw [pointRead,advanceField g t]
  exact sameReads M.pos (law g t).2

theorem raw (d i : Nat) (p : Point) :
    atPoint d i p=field d i p.1 (↑p.1+408-↑p.2) := by
  rw [atPoint,field]
  congr 1;omega

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    let x := Relay.Fixed.input p s
    let M := Relay.Fixed.policy
    let o := atPoint M.d (Relay.Fixed.amount x)
    (received o M ↔ Two.CM.Terminates p s) ∧
    (∀n u,Visit o M n u ↔ Visit (tap (Relay.Fixed.rowAt x)) M n u) := by
  dsimp only
  have v := Relay.Fixed.load (Relay.Fixed.input p s)
  have e := interchangeable (M:=Relay.Fixed.policy) v
  rw [physical] at e
  exact ⟨e.symm.trans (Relay.Fixed.correct ..),fun _ _ => (samePositions v).symm⟩

end Edge

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
