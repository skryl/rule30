import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteDiagnostic

/-! Changing only the raw pilot bit switches the table
arm. The entire preloaded suffix and the old lag are unchanged.
Taking the edit parameter false is exactly the unmodified run. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Table

open Tile.Memory (Table)

def before (w : List Bool) := 4*(23*(2*w.length)+2*w.count true)
def shiftBy (w : List Bool) := 1025+29*base w
def address (w : List Bool) : Int := 21618+↑(29*base w:Nat)
def switched (z : Table) (w : List Bool) (a b e : Bool) :=
  edit (run (start z w a b true) (shiftBy w)) (address w) e

variable {z : Table} {w : List Bool} {a b : Bool}

theorem original (z : Table) (w : List Bool) (a b : Bool) :
    switched z w a b false=run (start z w a b true) (shiftBy w) := rfl

theorem old (h : 2*w.length+2≤z.length) :
    base w=Tile.address (store z w.length) (before w) := by
  have l : w.count true≤w.length := List.count_le_length
  rw [before,store,Tile.Memory.price _ (by
    simp only [Tile.Memory.pack,List.length_append,List.length_replicate]
    omega)]
  rfl

theorem pilot (z : Table) (w : List Bool) (a b e : Bool) :
    switched z w a b e (address w)=(a ^^ e) := by
  have y := (selectBit z w a b).1 (base w) (Nat.le_refl _)
  rw [decide_eq_true rfl,Bool.true_and] at y
  cases e <;> simpa [switched,edit,address,shiftBy] using y

theorem place (w : List Bool) (a b : Bool) :
    before w+4*(Logic.output a b).toNat=index w a b := by
  unfold before index arm
  omega

theorem chosen (h : 2*w.length+2≤z.length) (a b e : Bool) :
    let v := store z w.length
    let k := Logic.output (a ^^ e) b
    let d := z[arm w (a ^^ e) b]'(bound h)
    let x := switched z w a b e
    Selected (run x (resume 150 v (before w))) (Tile.date (4*k.toNat)) d.1
      (Tile.suffix v (index w (a ^^ e) b)) := by
  have u := bound (a:=a ^^ e) (b:=b) h
  have y := afterEdit a b 150 (store z w.length) (length w) e
    ((weight w).trans (old h)) (i:=4*(Logic.output (a ^^ e) b).toNat)
    (by rw [place,←old h,←price u,weight];rfl)
  dsimp only at y
  rw [place,(read u).1,←old h,trial,
    show site 150 (base w)=address w by
      unfold site address;rw [show width 150=77332 by decide,show boot 150=55245 by decide];omega] at y
  exact y

theorem timing (h : 2*w.length+2≤z.length) (a b : Bool) :
    resume 150 (store z w.length) (before w)+Tile.date (4*(Logic.output a b).toNat)=
    time w a b-shiftBy w := by
  have e := Tile.balance (store z w.length) (before w)
  rw [←old h] at e
  have q := place w a b
  rw [time,resume,show delay 150=53202 by decide]
  unfold Tile.date shiftBy
  omega

theorem branch (h : 2*w.length+2≤z.length) (a b e : Bool) :
    let u := a ^^ e
    let d := z[arm w u b]'(bound h)
    let x := switched z w a b e
    let t := time w u b-shiftBy w
    x (address w)=u ∧ run x t (-469)=d.1 ∧ run x (t+445) (-606)=(!d.1) ∧
      run x (t+2639) (-1571)=(!d.1 && d.2) := by
  have g := chosen h a b e
  have y := g.first.data
  have f := g.contact
  have q := g.act
  rw [←run_add,timing h] at y
  rw [←run_add,←Nat.add_assoc,timing h] at f
  rw [←run_add,←Nat.add_assoc,timing h,Tile.suffix,Nat.add_zero,(read (bound h)).2] at q
  exact ⟨pilot _ _ _ _ _,y,f,q⟩

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Table
end Rule30.LampStop.Carrier29.Rim
