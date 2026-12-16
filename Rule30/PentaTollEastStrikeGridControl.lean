import Rule30.PentaTollEastStrikeGridStock
import Rule30.PentaTollEastStrikeGridGate

/-! Change the entire truth table from one 524288-tick slot to the
next. The two later flights and the return to packet 1 are shared
with the uncontrolled Grid. An arbitrary list of prescribed gates
fits the same western width, independently of the incoming bits. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Filter
open HiddenTile
open ForwardLoom.B75
open Routing.Op (Pins LeftEq)
open StrikePort (picked digit)
open Two.Feedback.Five (Held packet)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def primary (m : Lead) (y : Row) := Two.Feedback.Control.Dense.load (lead m) (Holly.batch Strike.second (target y))
def path (m : Mask) (y : Row) := primary (ordinary m) (Strike.pack early (marker (Strike.pack late y)))
def load (m : Mask) (y : Row) := Duet.circuit Quartet.reset (path m (finish y))

variable {x y : Row} {m : Mask} {i : StrikePort.Digit} {n : Nat}

theorem primaryPins (m : Lead) (h : Pins x n y) :
    Pins (primary m x) (14915+n) (primary m y) := by
  rw [show 14915+n=19*(lead m).length+(14877+n) by
    change 14915+n=19*2+(14877+n);omega]
  apply Two.Feedback.Control.Dense.pins (safe m)
  intro j l u
  apply Holly.Home.batchSame _ Strike.guards.2.2 u
  intro r b c
  change j+19*↑(5:Nat)≤r at b
  exact targetPins h r (by omega) c

theorem loadPins (m : Mask) (h : Pins x n y) :
    Pins (load m x) (524288+n) (load m y) := by
  have a := Duet.supplyPins Quartet.reset (primaryPins (ordinary m)
    (packPins early (markerPins (packPins late (finishPins h)))))
  rw [lengths.1,lengths.2,show 69537+(14915+(98296+(14915+(311336+(15289+n)))))=524288+n by omega] at a
  exact a

theorem route (h : Held x (path m y) (StrikePort.state i)) :
    Zone x (accepts m i) ∧ Holly.Held (run x 439462) y 2 := by
  have f : Loaded x (target (Strike.pack early (marker (Strike.pack late y)))) (ordinary m) i := h
  have pulse := f.pulse
  have launch := f.launch
  rw [(normal m i).1] at pulse
  rw [(normal m i).2] at launch
  have g : Flight x (Strike.pack early (marker (Strike.pack late y))) (accepts m i) :=
    ⟨by decide,launch⟩
  have a := train (cs:=early) (y:=marker (Strike.pack late y)) g
  rw [lengths.1,merge] at a
  have b := train (cs:=late) (y:=y) (fixed (y:=Strike.pack late y) a.2)
  rw [lengths.2,arrive,←run_add,←run_add] at b
  exact ⟨⟨pulse,a.1,b.1⟩,b.2⟩

theorem cycle (h : Held x (load m y) 1) :
    Zone (run x 69537) (accepts m (picked x)) ∧ Held (run x 524288) y 1 := by
  have v := Duet.round (y:=path m (finish y)) (Quartet.erased 1) h
  rw [Duet.sensor,(StrikePort.convert _ _).1] at v
  obtain ⟨a,b⟩ := route (i:=picked x) (m:=m) (y:=finish y) v
  have f := returns b
  rw [←run_add,←run_add] at f
  exact ⟨a,f⟩

abbrev Program := Nat → Mask

def controller : Controller Mask := ⟨load,fun m {_ _ _} h => loadPins m h⟩
abbrev supply := controller.supply
abbrev row (p : Program) := controller.row p 1

theorem row_eq (p : Program) (u : List Bool) (j : Int) :
    row p u j = if j<0 then supply p 0 j else if j<8 then (packet 1).testBit j.toNat
    else u[(j-8).toNat]?.getD false := rfl

theorem assembled (p : Program) (n : Nat) :
    LeftEq (supply p n) (load (p n) (supply p (n+1))) := controller.assembled p n

theorem seed (p : Program) (u : List Bool) : Held (row p u) (supply p 0) 1 :=
  controller.seed p 1 u

variable {p : Program}

theorem runs (h : Held x (supply p 0) 1) (k : Nat) :
    Held (run x (524288*k)) (supply p k) 1 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact (cycle (m:=p k) (y:=supply p (k+1)) ⟨ih.base.trans (assembled p k),ih.data⟩).2

/-- The two raw cells are read eight ticks apart. The second is
complemented by the Duet landing before the truth table is applied. -/
def event (p : Program) (x : Row) (k : Nat) :=
  accepts (p k) (digit (run x (524288*k+69108) 168) (run x (524288*k+69116) 165))

theorem every (h : Held x (supply p 0) 1) (k : Nat) :
    Zone (run x (524288*k+69537)) (event p x k) := by
  have y := runs h k
  rw [event,run_add,run_add,run_add]
  exact (cycle (m:=p k) (y:=supply p (k+1)) ⟨y.base.trans (assembled p k),y.data⟩).1

theorem readings (h : Held x (supply p 0) 1) (k : Nat) :
    run x (524288*k+69537) 5=run x (524288*k+69108) 168 ∧
    run x (524288*k+69537) 4=(!run x (524288*k+69116) 165) ∧
    run x (524288*k+69556) (-8)=event p x k := by
  have z := (every h k).pin
  rw [←run_add,Nat.add_assoc] at z
  have b := runs h k
  have a := Duet.reading (x:=run x (524288*k)) (y:=path (p k) (finish (supply p (k+1))))
    (Quartet.erased 1) ⟨b.base.trans (assembled p k),b.data⟩
  refine ⟨?_,?_,z⟩
  · rw [run_add,run_add];exact a.1
  rw [run_add,run_add];exact a.2

end Rule30.Penta.Toll.East.StrikeGrid.Filter
