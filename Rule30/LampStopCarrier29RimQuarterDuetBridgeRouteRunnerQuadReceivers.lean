import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadChain

/-! At every subsequent NOR address, a true
result is the first hit ever on its own twelve stationary sites.
The disabled control never hits any of those receivers. -/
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
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
variable {x : Row} {v : Plan} {t j : Nat} {w : List Bool} {b : Bool}

def fires (z : Row) (j : Nat) :=
  ∀i : Nat,i<12 → z (-4355-7714*↑j-↑i)=Tile.Mark.symbol.testBit i

def first (x : Row) (j t : Nat) :=
  fires (run x t) j ∧ ∀i<t,¬fires (run x i) j

theorem located (x : Row) (j t : Nat) :
    fires (run x t) j ↔ Tile.Mark.present (frame x t) (t+4355+7714*j) := by
  unfold fires Tile.Mark.present
  simp only [Ruler.frame,show ∀i : Nat,(-↑(t+4355+7714*j+i:Nat):Int)+↑t=
    -4355-7714*↑j-↑i by intro;omega]

theorem dark (v : Plan) (w : List Bool) (j t : Nat) : ¬fires (run (row v w false) t) j := by
  rw [located]
  exact Safe.excludes (fun r => (safe v 0 r).pre (p:=23) (k:=6) (by decide))
    (by decide) (boundary _ _ _) (off _ _) _ _ (by omega)

theorem protectAll (v : Plan) (w : List Bool) (j : Nat)
    (a : (v (count w+j)).1=false) (c : (v (count w+j)).2=false) :
    first (row v w true) j (whenZero w+21618*j+10780) := by
  have y := chain (reached v w) j a c
  rw [ray] at y
  constructor
  · rw [located]
    have g := mark (reached v w) j a c
    rw [←Ruler.add,show 6+29332*count w+(21618*j+11799)=whenZero w+21618*j+10780 by
          unfold whenZero;omega,
      show ray w+29332*j+14666+1492=whenZero w+21618*j+10780+4355+7714*j by
          unfold ray whenZero;omega] at g
    exact g
  intro r l
  rw [located]
  by_cases z : r<6
  · exact shield (fun r => (safe v 0 r).pre (p:=23) (k:=6) (by decide)) (by decide)
      (boundary _ _ _) (arrival v w).prior _ _ (by omega)
  have h := saved (launch v w) (d:=3886+7714*j) (by omega)
    (t:=21618*j+11799) (by rw [←Ruler.add];exact y)
    (r-6) (by unfold whenZero at l;omega)
  rw [←Ruler.add,show 6+(r-6)=r by omega,
    show 2+(473+(3886+7714*j)+(r-6))=r+4355+7714*j by omega] at h
  exact h

theorem fresh (h : Tile.first (row v w b) t) (j : Nat) :
    first (row v w b) j (t+21618*j+10780) ↔
      (v (count w+j)).1=false ∧ (v (count w+j)).2=false := by
  have f := (stream h j).2.1
  obtain ⟨rfl,rfl⟩ := (exactly v w b t).mp h
  constructor
  · intro a
    have g := a.1 0 (by decide)
    rw [Int.natCast_zero,Int.sub_zero,f] at g
    change nor _ _=true at g
    simpa [nor] using g
  exact fun a => protectAll v w j a.1 a.2

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
