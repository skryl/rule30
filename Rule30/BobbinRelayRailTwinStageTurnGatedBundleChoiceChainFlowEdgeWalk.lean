import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeCouple

/-! One observation procedure can query either an actual Rule 30 field or the translated boundary. Specify the procedure without any access to the input number. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

namespace Edge

inductive Visit : Field → Machine → Nat → Point → Prop
  | first {o M} : Visit o M 0 (0,0)
  | step {o M n p q} : roundTrip o M p → Visit (movePoint o p) M n q →
      Visit o M (n+1) (Paths.join p q)

def received (o : Field) (M : Machine) :=
  ∃n p, Visit o M n p ∧ flashAt (movePoint o p) M.d

theorem compose (o : Field) (p q : Point) :
    movePoint o (Paths.join p q)=movePoint (movePoint o p) q := by
  funext x
  simp only [movePoint,Paths.join,Nat.add_assoc]

theorem pointRead (y : Row) (p : Point) :
    movePoint (tap y) p=tap (move y p) := by
  funext q
  dsimp only [movePoint,Paths.join,tap,move]
  rw [resumed]
  congr 1;omega

theorem direct (y : Row) (M : Machine) (u : Point) :
    roundTrip (tap y) M u ↔ cycle y M u := by
  simp only [roundTrip,pointRead]
  rfl

theorem flagDirect (y : Row) {d : Nat} (h : 0<d) :
    flashAt (tap y) d ↔ signal y d := by
  apply exists_congr
  intro r
  change Paths.reads y d r 0 ↔ first y d r ∧ answer y d r=true
  rw [byCells]
  simp [report,lagBit,answer,h]

variable {o : Field} {M : Machine} {p q : Point} {y : Row} {n i : Nat}

theorem byRow : Visit (tap y) M n p ↔ Reached y M n p := by
  induction n generalizing y p with
  | zero =>
    constructor
    · intro e;cases e;exact .first
    · intro e;cases e;exact .first
  | succ n ih =>
    constructor
    · intro e
      cases e with
      | step t u =>
        rw [pointRead] at u
        exact .step ((direct ..).mp t) (ih.mp u)
    intro e
    cases e with
    | step t u =>
      refine .step ((direct ..).mpr t) ?_
      rw [pointRead]
      exact ih.mpr u

theorem physical (y : Row) (M : Machine) :
    received (tap y) M ↔ detects y M := by
  simp only [received,byRow,pointRead,flagDirect _ M.pos,detects]

theorem byEdge (g : admits y M.d i) :
    Visit (atPoint M.d i) M n p ↔ Reached y M n p := by
  induction n generalizing y i p with
  | zero =>
    constructor
    · intro e;cases e;exact .first
    · intro e;cases e;exact .first
  | succ n ih =>
    constructor
    · intro e
      cases e with
      | step t u =>
        have r := (cycleMatched g).mpr t
        rw [go g r] at u
        exact .step r ((ih (update g r).2).mp u)
    intro e
    cases e with
    | step t u =>
      refine .step ((cycleMatched g).mp t) ?_
      rw [go g t]
      exact (ih (update g t).2).mpr u

theorem advanceField (g : admits y M.d i) (v : Reached y M n p) :
    movePoint (atPoint M.d i) p=atPoint M.d (iterateSource M.next i n) := by
  induction v generalizing i with
  | first =>
    funext x
    simp [movePoint,Paths.join,iterateSource]
  | step t u ih =>
    rw [compose,go g t,iterateSource]
    exact ih (update g t).2

end Edge

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
