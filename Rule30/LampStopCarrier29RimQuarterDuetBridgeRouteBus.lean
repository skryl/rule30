import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteSelect

/-! The first reply supplies a live lag. At every later literal, read
all sixteen truth tables of the test for equality to a chosen lower
bound and the new operand. No evolution is restarted at the probes. -/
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
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 8192


namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Bus

open Tile (Cells Ready Stock)

variable {x : Row} {b p : Bool} {n k j t : Nat} {v : Cells}

/-- The six probe rays of an ordinary slot fit in the Fan plate. -/
theorem plateLogic (l : 2≤n) (a : Arrival x n 0 (29*k))
    (g : Strip x n 645 (plate b)) (h : j≤k) (op : Fan.Op) :
    frame x (29*j+Fan.age op) (Fan.site n op)=Fan.gate op (decide (j=k)) (!b) := by
  let y := complete x n (Carrier29.start (!b)).testBit
  have A : Agree (Rearm.West x n) (Carrier29.start (!b)).testBit 65 := by
    intro i z
    exact (g i (by omega)).trans (Pilot.origin b ⟨i,z⟩)
  have v : ∀i≥(1:Int)-↑(n+65:Nat),x i=y i := localCopy A
  have u : Carrier29.Slot y n (!b) 0 := by
    intro i _
    exact congrFun (completed x n (Carrier29.start (!b)).testBit) i
  have d : Arrival y n 0 (29*j+29*(k-j)) := by
    rw [show 29*j+29*(k-j)=29*k by omega]
    exact Meter.same a (fun i z => (v i (by omega)).symm)
  have f := Fan.compute l u d op
  rw [show decide (k-j=0)=decide (j=k) by rw [decide_eq_decide];omega] at f
  have e := Fan.bounds op
  rw [Ruler.same v _ _ (by unfold Fan.site;omega)]
  exact f

theorem panel (g : Ready x n k b) (h : j≤k) (op : Fan.Op) :
    frame x (976+(29*j+Fan.age op)) (Fan.site (n+1430) op)=
      Fan.gate op (decide (j=k)) (!b) := by
  rw [Ruler.add]
  exact plateLogic (by omega) g.entry g.gate h op

def mask (a b c d : Bool) : Fan.Op :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat,by
    cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

def code (f : Bool → Bool → Bool) : Fan.Op :=
  mask (f true true) (f false true) (f true false) (f false false)

theorem lookup (f : Bool → Bool → Bool) (p b : Bool) :
    Fan.gate (code f) (!p) (!b)=f p b := by
  have g : ∀a b c d u v : Bool,
      Fan.gate (mask a b c d) (!u) (!v)=
        (if v then (if u then a else b) else (if u then c else d)) := by decide +kernel
  unfold code
  rw [g]
  cases p <;> cases b <;> rfl

/-- Time relative to the first answer and absolute physical site. -/
def tick (j : Nat) (op : Fan.Op) := 2596+29*j+Fan.age op
def site (i j : Nat) (op : Fan.Op) : Int :=
  ↑(tick j op)-↑(4148+3741*i+Fan.pos op:Nat)

theorem observe (s : Stock (frame x 1620) 2718 v)
    (a : Arrival (frame x 1620) 2718 0 (29*k)) (i : Nat)
    (h : k+Tile.lag v i=j+p.toNat) (f : Bool → Bool → Bool) :
    run x (tick j (code f)) (site i j (code f))=f p (v i) := by
  have g := panel (s.atCell (by decide) a i) (j:=j) (by omega) (code f)
  rw [←Ruler.add,show 1620+(976+(29*j+Fan.age (code f)))=tick j (code f) by unfold tick;omega,
    Ruler.frame,Fan.site,show (-↑(2718+3741*i+1430+Fan.pos (code f):Nat):Int)+
        ↑(tick j (code f))=site i j (code f) by unfold site;omega,
    h,show decide (j=j+p.toNat)=(!p) by cases p <;> simp,lookup] at g
  exact g

theorem stream (g : Selected x t p v) (i : Nat) (f : Bool → Bool → Bool) :
    run x (t+tick (Tile.lag v i) (code f)) (site i (Tile.lag v i) (code f))=f p (v i) := by
  rw [run_add]
  exact observe g.next.2 g.next.1 i (Nat.add_comm _ _) f

/-- A separate intervention at the first answer only. -/
theorem diagnostic (g : Selected x t p v) (e : Bool) (i : Nat) (f : Bool → Bool → Bool) :
    run (Tile.change (run x t) e) (tick (Tile.lag v i) (code f))
      (site i (Tile.lag v i) (code f))=f (p ^^ e) (v i) :=
  observe (g.count e).2 (g.count e).1 i (Nat.add_comm _ _) f

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Bus
end Rule30.LampStop.Carrier29.Rim
