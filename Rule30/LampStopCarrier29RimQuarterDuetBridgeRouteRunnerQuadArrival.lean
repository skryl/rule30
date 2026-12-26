import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadDelay

/-! All three values of the sum give first local hits.
Each receiver is stationary. Its index and offset here describe which
receiver the trajectory reaches, not an edit to the initial condition. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
variable {x : Row} {v : Plan} {t j u : Nat} {w : List Bool} {b : Bool}

def sensor (z : Row) (j u : Nat) :=
  ∀i : Nat,i<12 → z (-4355-7714*↑j+↑u-↑i)=Tile.Mark.symbol.testBit i

def arrives (x : Row) (j u t : Nat) :=
  sensor (run x t) j u ∧ ∀i<t,¬sensor (run x i) j u

theorem position (x : Row) (j t : Nat) (l : u≤58) :
    sensor (run x t) j u ↔ Tile.Mark.present (frame x t) (t+4355+7714*j-u) := by
  unfold sensor Tile.Mark.present
  simp only [Ruler.frame,show ∀i : Nat,(-↑(t+4355+7714*j-u+i:Nat):Int)+↑t=
    -4355-7714*↑j+↑u-↑i by intro;omega]

theorem delayed (h : Tile.first (row v w b) t) (j : Nat) :
    let u := delay v (count w+j)
    arrives (row v w b) j u (t+21618*j+10780+u) := by
  obtain ⟨rfl,rfl⟩ := (exactly v w b t).mp h
  let z := delay v (count w+j)
  have l : z≤58 := bound _ _
  have a := advance (reached v w) j
  have g := a.2
  have y := a.1
  rw [ray] at y
  constructor
  · rw [position _ _ _ l]
    rw [←Ruler.add,show 6+29332*count w+(21618*j+(11799+z))=whenZero w+21618*j+10780+z by
          unfold whenZero;omega,
      show ray w+29332*j+16158=whenZero w+21618*j+10780+z+4355+7714*j-z by
          unfold ray whenZero;omega] at g
    exact g
  intro r f
  rw [position _ _ _ l]
  by_cases c : r<6
  · exact shield (fun r => (safe v 0 r).pre (p:=23) (k:=6) (by decide)) (by decide)
      (boundary _ _ _) (arrival v w).prior _ _ (by omega)
  have q := savedWide (launch v w) (d:=3886-z+7714*j) (by omega)
    (t:=21618*j+(11799+z)) (by rw [←Ruler.add];exact y)
    (r-6) (by unfold whenZero at f;omega)
  rw [←Ruler.add,show 6+(r-6)=r by omega,
    show 2+(473+(3886-z+7714*j)+(r-6))=r+4355+7714*j-z by omega] at q
  exact q

theorem absent (v : Plan) (w : List Bool) (j t : Nat) (l : u≤58) :
    ¬sensor (run (row v w false) t) j u := by
  rw [position _ _ _ l]
  exact Safe.excludes (fun r => (safe v 0 r).pre (p:=23) (k:=6) (by decide))
    (by decide) (boundary _ _ _) (off _ _) _ _ (by omega)

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
