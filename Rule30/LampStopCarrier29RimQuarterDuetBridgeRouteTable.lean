import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteFirst

/-! Two independent instructions for every input popcount.
The fresh western table depends on input length alone once the
instructions have been set. The earlier gate computes which of
the two entries is selected. All observations use stationary sites. -/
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

open Tile.Memory (Table pack)

def slots (w : List Bool) :=
  List.replicate (68*w.length) true ++ copies 300 w ++ List.replicate (38*w.length) false
def store (z : Table) (m : Nat) := Tile.Memory.cells (pack z (2*m))
def arm (w : List Bool) (a b : Bool) := 2*w.count true + (Logic.output a b).toNat
def index (w : List Bool) (a b : Bool) := 4*(23*(2*w.length)+arm w a b)
def time (w : List Bool) (a b : Bool) := 55245+Tile.date (index w a b)
def initial (z : Table) (w : List Bool) (a b fire : Bool) :=
  board a b 150 (store z w.length) (slots w) fire
def start (z : Table) (w : List Bool) (a b fire : Bool) :=
  station (initial z w a b fire) 150

variable {z : Table} {w : List Bool} {a b : Bool}

theorem length (w : List Bool) : (slots w).length=203*(2*w.length) := by
  simp only [slots,List.length_append,Rim.width,List.length_replicate]
  omega

theorem weight (w : List Bool) :
    3416*(2*w.length)+(slots w).count true=150*(23*(2*w.length)+2*w.count true) := by
  simp [slots,List.count_append,List.count_replicate,Rim.tally]
  omega

theorem bound (h : 2*w.length+2≤z.length) : arm w a b<z.length := by
  have l : w.count true≤w.length := List.count_le_length
  unfold arm
  cases Logic.output a b <;> simp <;> omega

theorem room (h : arm w a b<z.length) :
    23*(2*w.length)+arm w a b<(pack z (2*w.length)).length := by
  simp only [pack,List.length_append,List.length_replicate]
  omega

theorem price (h : arm w a b<z.length) :
    3416*(2*w.length)+(slots w).count true+150*(Logic.output a b).toNat=
      Tile.address (store z w.length) (index w a b) := by
  rw [weight,store,index,Tile.Memory.price _ (Nat.le_of_lt (room h))]
  unfold arm
  omega

theorem read (h : arm w a b<z.length) :
    store z w.length (index w a b)=z[arm w a b].1 ∧
    store z w.length (index w a b+1)=z[arm w a b].2 := by
  have f {i : Nat} := Tile.Memory.entry (i:=i) _ (room h)
  have q := f (i:=0) (by decide)
  have s := f (i:=1) (by decide)
  have g : (pack z (2*w.length))[23*(2*w.length)+arm w a b]'(room h)=z[arm w a b] := by
    simp [pack,List.getElem_append_right,Nat.add_sub_cancel_left]
  rw [Nat.add_zero,g] at q
  rw [g] at s
  exact ⟨q,s⟩

theorem answer (h : arm w a b<z.length) :
    Selected (start z w a b true) (time w a b) z[arm w a b].1
      (Tile.suffix (store z w.length) (index w a b)) := by
  rw [←(read h).1]
  have c := receive a b 150 _ (length w) (by decide) (price h)
  rw [show boot 150=55245 by decide] at c
  exact c

theorem answerAt (h : arm w a b<z.length) (fire bit : Bool) (t : Nat) :
    Tile.Response (start z w a b fire) t bit ↔
      fire=true ∧ t=time w a b ∧ bit=z[arm w a b].1 := by
  cases fire
  · exact ⟨fun q => (silent a b 150 _ (length w) (by decide) t q.here).elim,fun y => by cases y.1⟩
  refine ⟨fun q => ⟨rfl,q.unique (answer h).first⟩,?_⟩
  rintro ⟨_,rfl,rfl⟩
  exact (answer h).first

theorem command (h : arm w a b<z.length) :
    let x := start z w a b true
    let d := z[arm w a b]
    let t := time w a b
    Tile.Response x t d.1 ∧ run x (t+445) (-606)=(!d.1) ∧
    run x (t+2639) (-1571)=(!d.1 && d.2) := by
  have u := answer h
  have f := u.act
  rw [Tile.suffix,Nat.add_zero,(read h).2] at f
  exact ⟨u.first,u.contact,f⟩

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Table
end Rule30.LampStop.Carrier29.Rim
