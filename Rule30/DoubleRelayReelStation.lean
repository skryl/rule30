import Rule30.DoubleRelayReelFeedChange
import Rule30.MovingReelDetector

/-!
A stationary implementation of the three-input Feed gate. The selected
four-site code directly enters one of three Holly phases. An eastbound
flight restores exactly that code before the return command writes the
next three digits. Only an active middle contact starts phase zero.
-/
namespace Rule30.DoubleRelay.Reel.Station
open CyclicScan ForwardLoom.Braid HiddenTile
open HiddenTile.Holly.Home (Nine.arrive)
open Routing (Op)
open Routing.Op (LeftEq Pins readied preserve)
open Packet (Has)
open Nand (middle)
open Feed (packet restore input update)
set_option Elab.async false

def period : Nat := 12228
def up : Op := ⟨12,23,3547574,12⟩
def down : Op := ⟨8,11,1587,6⟩
def phase (p : Nand.Pair) : Holly.Phase := if p.1 then (if p.2 then 0 else 3) else 6
def arrives (p : Nand.Pair) := Holly.Home.Nine.arrive (phase p)
def landing (h : Bool) (y : Row) := down.load ((restore h).load y)
def route (h : Bool) (y : Row) := Shuttle.flight 26 (landing h y)
def plate (h : Bool) (y : Row) := Nand.load (up.load (route h y))

structure Prepared (x y : Row) (p : Nand.Pair) (c h : Bool) : Prop where
  base : LeftEq x (plate h y)
  data : packet x p c

variable {x y : Row} {p : Nand.Pair} {c h : Bool} {n : Nat}

theorem phaseZero (p : Nand.Pair) (c : Bool) : phase (input p c)=0 ↔ (update p c).1=false := by
  obtain ⟨a,b⟩ := p
  decide +revert +kernel

theorem upSafe : up.Safe := by constructor <;> decide +kernel
theorem downSafe : down.Safe := by constructor <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
private theorem upTest (p : Nand.Pair) :
    Holly.width (phase p)+2*12≤23+(4+8) ∧
    ∀ j : Fin 256, Relay.test up 4 (Holly.width (phase p))
      (middle p) (Holly.data (phase p)) j.val=true := by
  obtain ⟨a,b⟩ := p
  decide +revert +kernel

private theorem downTest (p : Nand.Pair) :
    4+2*8≤11+(Holly.width (arrives p)+0) ∧
    ∀ j : Fin 1, Relay.test down (Holly.width (arrives p)) 4
      (Holly.data (arrives p)) (middle p) j.val=true := by
  obtain ⟨a,b⟩ := p
  decide +revert +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
private theorem finishTest (p : Nand.Pair) (h : Bool) :
    ∀ j : Fin 256, Relay.test (restore h) 4 8 (middle p)
      (Feed.row (Nand.update p) h) j.val=true := by
  obtain ⟨a,b⟩ := p
  decide +revert +kernel

theorem raised (l : LeftEq x (up.load y)) (d : Has x 0 4 (middle p)) :
    Holly.Held (Twin.after x 12 (-11)) y (phase p) := by
  obtain ⟨a,b⟩ := readied upSafe l
  rw [show Twin.after x 12 (-11)=up.turn x from (Twin.turn up x (-11) (by decide)).symm]
  exact ⟨b, Relay.act (k:=8) a d (upTest p).1 (upTest p).2⟩

theorem lowered (d : Holly.Held x (down.load y) (arrives p)) :
    LeftEq (Twin.after x 8 (-3)) y ∧ Has (Twin.after x 8 (-3)) 0 4 (middle p) := by
  obtain ⟨a,b⟩ := readied downSafe d.base
  rw [show Twin.after x 8 (-3)=down.turn x from (Twin.turn down x (-3) (by decide)).symm]
  exact ⟨b,Relay.act (k:=0) a d.word (downTest p).1 (downTest p).2⟩

theorem finished (l : LeftEq x ((restore h).load y)) (d : Has x 0 4 (middle p)) :
    LeftEq (Twin.after x 15 (-11)) y ∧ packet (Twin.after x 15 (-11)) (Nand.update p) h := by
  obtain ⟨a,b⟩ := readied (Feed.safe h) l
  rw [show Twin.after x 15 (-11)=(restore h).turn x from
    (Twin.turn (restore h) x (-11) (by rfl)).symm]
  exact ⟨b,Relay.act (k:=8) a d (by change 8+2*15≤26+(4+8);decide) (finishTest p h)⟩

theorem plateSame (h : Bool) (g : Pins x n y) : Pins (plate h x) (period+n) (plate h y) := by
  have z := Nand.keep (preserve upSafe (Shuttle.flightSame 26
    (preserve downSafe (preserve (Feed.safe h) g))))
  rw [show up.width=23 by rfl,show down.width=11 by rfl,show (restore h).width=26 by rfl,
    show 12+(23+(Shuttle.advance 26+(11+(26+n))))=period+n by unfold Shuttle.advance period;omega] at z
  exact z

theorem Prepared.contact (g : Prepared x y p c h) :
    run x 12 1=(!(update p c).1) :=
  Feed.contact (y:=up.load (route h y)) g.base g.data

theorem Prepared.send (g : Prepared x y p c h) :
    Holly.Held (Twin.after x 23 (-12)) (route h y) (phase (input p c)) := by
  have a : LeftEq x (Nand.load (up.load (route h y))) := g.base
  have b := raised (Feed.sent a g.data) (Feed.merged a g.data)
  have e : Nand.first x=Twin.after x 11 (-1) := by
    funext i
    rw [Nand.first,Twin.after,ForwardLoom.Braid.view]
    congr 1
    omega
  rw [e,Twin.combine] at b
  exact b

theorem Prepared.receive (g : Prepared x y p c h) :
    LeftEq (Twin.after x 12213 11) ((restore h).load y) ∧
      Has (Twin.after x 12213 11) 0 4 (middle (input p c)) := by
  have a := Shuttle.fly (d:=26) (y:=landing h y) g.send
  have b := lowered (p:=input p c) (y:=(restore h).load y) a
  rw [Twin.combine,Twin.combine] at b
  exact b

theorem Prepared.returns (g : Prepared x y p c h) :
    LeftEq (run x period) y ∧ packet (run x period) (update p c) h := by
  obtain ⟨l,d⟩ := g.receive
  have a := finished l d
  rw [Twin.combine,show Twin.after x (12213+15) (11+ -11)=run x period by
    funext i;rw [Twin.after,ForwardLoom.Braid.view,show (11:Int)+ -11+i=i by omega];rfl] at a
  exact a

end Rule30.DoubleRelay.Reel.Station
