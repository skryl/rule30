import Rule30.WatchHeadCanalOffsetRank

/-! Advancing the complete installation along one orbit shifts
every genuine Queue ray equally in absolute coordinates. -/
namespace Rule30.SparseTag.Square.Offset
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open Pivot (domain)
set_option maxRecDepth 4500

namespace Advance
variable (q : Clock) (e : Nat)

def t := q.P*e

theorem physical (i : Int) : run q.x (t q e) i=q.row e (i-↑(t q e)) := by
  rw [Clock.row,Ruler.frame,t,Int.sub_add_cancel]

theorem frameAt (s : Nat) (i : Int) :
    Ruler.frame (run q.x (t q e)) s i=Ruler.frame (q.row e) s (i-↑(t q e)) := by
  rw [Clock.row,←Ruler.add,Ruler.frame,Ruler.frame,←run_add]
  unfold t
  congr 1;omega

def clock : Clock where
  x := run q.x (t q e)
  d := q.d+↑(t q e)
  P := q.P
  E := q.E+e
  B := q.distance
  H := by
    intro i l
    rw [frameAt,physical]
    exact (Focus.age q e).H _ (by change q.d≤_;omega)
  L j := by
    rw [frameAt,physical,show q.d+↑(t q e)-↑(q.distance j)-↑(t q e)=q.tap j by
      unfold Clock.tap;omega,←q.add]
    exact (q.front e j).1

theorem onRay (k : Nat) : (clock q e).tap k=q.tap k+↑(t q e) := by
  apply Rightmost.unique ((clock q e).change k)
  change Rightmost (Ruler.frame (run q.x (t q e)) (q.P*2^k)) (run q.x (t q e)) _
  constructor
  · rw [frameAt,physical,Int.add_sub_cancel,←q.add]
    exact (q.front e k).1
  intro i h
  rw [frameAt,physical,←q.add]
  exact (q.front e k).2 (i-↑(t q e)) (by omega)

theorem loaded {p : CTS.Program} (a : q.Loaded p) : (clock q e).Loaded p := by
  refine Eq.trans ?_ (Focus.agedLoaded q e a)
  unfold Clock.table
  congr 1
  funext i
  change Ruler.frame (run q.x (t q e)) (q.P-1) (q.d+↑(t q e)+1+↑i.val)=_
  rw [frameAt,show q.d+↑(t q e)+1+↑i.val-↑(t q e)=q.d+1+↑i.val by omega]
  rfl

end Advance

variable (n : Nat) (xs w : Bits)

def clock := Advance.clock (Pivot.clock n w) (offset n xs)
def physical := run (Pivot.physical n w) (elapsed n xs)

theorem actual : (clock n xs w).x=physical n xs w := by
  have g (q : Clock) (e : Nat) : (Advance.clock q e).x=run q.x (q.P*e) := rfl
  rw [clock,g,Pivot.actual,physical,elapsed,(Pivot.uniform n w).1,Tide.period]
theorem rate : (clock n xs w).P=2^28 := (Pivot.uniform n w).1
theorem loaded : (clock n xs w).Loaded program := Advance.loaded _ _ (Pivot.loaded n w)

theorem headRay : (clock n xs w).tap (address n+1)=Pivot.ray n+↑(elapsed n xs) := by
  rw [clock,Advance.onRay,(Pivot.uniform n w).2];rfl

theorem initialRank (a : xs.length=armSize n) (p : domain n w) :
    (clock n xs w).E=launch 0 (put n xs w) := by
  rw [launchAt n xs w a p];rfl

variable (a : xs.length=armSize n)
include a

theorem location : (clock n xs w).tap (address n+1)+↑(contact n xs)=Pivot.point n := by
  rw [headRay,Int.add_assoc,←Int.natCast_add,date n xs a];rfl

theorem meet (j : Nat) :
    run (physical n xs w) (contact n xs+j)=run (Pivot.sample n w) j := by
  rw [physical,←run_add,←Nat.add_assoc,date n xs a,run_add]
  rfl

theorem sample : run (physical n xs w) (contact n xs)=Pivot.sample n w := by
  rw [physical,←run_add,date n xs a];rfl

theorem tap : run (physical n xs w) (contact n xs)
    ((clock n xs w).tap (address n+1)+↑(contact n xs))=Pivot.signal n w := by
  rw [sample n xs w a,location n xs w a,Pivot.contact n w]

end Rule30.SparseTag.Square.Offset
