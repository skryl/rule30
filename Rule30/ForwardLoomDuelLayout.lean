import Rule30.ForwardLoomDuelClock

/-! Install the two arms on the actual fast Queue. Geometry
and contact age are supplied separately. -/
namespace Rule30.ForwardLoom.Duel
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Focus.Path (seed)

structure Layout (p : CTS.Program) where
  east : Nat
  west : Nat
  age : Nat
  address : Nat

namespace Layout
variable {p : CTS.Program} (s : Layout p)

def ticks := (seed p).P*s.age
def sense := Focus.sense (seed p) s.address
def tap := pin s.east
def signal := s.ticks+(15+finish s.east s.west)
def start (e : Nat) := line s.east s.west (seed p) e s.age (s.address+1)
def desk (e : Nat) := clock s.east s.west s.ticks
  (Focus.age (seed p) e) (s.address+1) (Focus.power (Fast.raw p))
def picture (v : Word) :=
  reading s.east s.west fun i =>
    (seed p).row (launch s.address v) ((seed p).tap (s.address+1)+(i-s.tap))

variable (e : Nat)

theorem loaded : (s.desk e).Loaded p :=
  (tableFixed s.east s.west s.ticks (Focus.age (seed p) e) (s.address+1)
    (Focus.power (Fast.raw p)) _).trans (Focus.agedLoaded _ _ (Focus.literal p))

theorem position : (s.desk e).tap (s.address+1)+↑s.ticks=s.tap := by
  rw [desk,selected,origin,Int.sub_add_cancel]
  rfl

theorem contact :
    run (s.start e) s.ticks s.tap=(s.desk e).row s.age ((s.desk e).tap (s.address+1)) := by
  rw [Fast.Clock.row,Ruler.frame,show (s.desk e).P*s.age=s.ticks from rfl,position]
  rfl

theorem real :
    run (s.start e) s.ticks s.tap=(seed p).row (e+s.age) ((seed p).tap (s.address+1)) := by
  dsimp only [start,line,panel,tap,ticks]
  rw [kept _ _ _ _ _ _ (by omega),view,Int.sub_self,Int.add_zero]

theorem head (v : Word) (h : e+s.age=launch s.address v) :
    run (s.start e) s.ticks s.tap=s.sense ↔ v.head?=some true := by
  have g := Rotor.Front.Pair.Compass.Queue.Flare.Key.head
    (c:=Focus.age (seed p) e) (n:=s.age) (j:=s.address) (w:=v) h
  rw [Focus.polarity,Focus.location,Focus.aged] at g
  rw [s.real]
  exact g

theorem report (h : Enough s.east s.ticks) :
    Outcome (s.start e) s.signal (Accept s.east s.west (!(run (s.start e) s.ticks s.tap))) := by
  dsimp only [start,line,panel,tap,ticks]
  rw [kept _ _ _ _ _ _ (by omega)]
  exact Duel.signal _ _ _ _ h

theorem seen (h : Enough s.east s.ticks) (v : Word) (a : e+s.age=launch s.address v) :
    run (s.start e) s.ticks=s.picture v := by
  dsimp only [start,line,panel,ticks,picture]
  rw [contactRow _ _ _ ((seed p).P*s.age) h]
  apply congrArg (reading s.east s.west)
  funext i
  rw [view,a]
  rfl

theorem outside (s₂ : Layout p) (j : s.east=s₂.east) (k : s.west=s₂.west)
    (a : s.address=s₂.address) (v w : Word) (i : Int) (h : i≠s.tap) :
    s.picture v i=s₂.picture w i := by
  rw [picture,picture,tap,tap,←j,←k,←a]
  rcases Int.lt_or_gt_of_ne h with l|l
  · exact commonReading _ _ _ _ i l
  rw [crossing _ _ _ _ (by unfold tap at l;omega),crossing _ _ _ _ (by unfold tap at l;omega)]
  have g (u : Word) : launch s.address u=2^s.address+2^(s.address+1)*(body u/2) := by
    rw [formula,Nat.mul_add,Nat.mul_one,Nat.pow_succ,Nat.mul_assoc,twice,Nat.add_comm]
  rw [g v,g w,(seed p).periodic _ _ _ _ (by unfold tap at l;omega),
    (seed p).periodic _ _ _ _ (by unfold tap at l;omega)]

end Layout
end Rule30.ForwardLoom.Duel
