import Rule30.ForwardLoomBraidBell110BobbinPrefix

namespace Rule30.ForwardLoom.Bobbin.Port
open Rule30.HiddenTile
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rule30.ForwardLoom.Braid.Bell110Dock
open Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.ForwardLoom.Braid.Bell110Dock.East.Link (Ladder.install)

open Fifo (compiled)

def origin (n : Nat) (w : Word) := Link.Ladder.install n (encoded w)
def sender (n : Nat) (w : Word) := Link.Ladder.clock n (encoded w) (compiled w).length 256
  (Binary.age 0 (compiled w)) (by omega) (by decide) (loadedField (compiled w))

theorem actual (n : Nat) (w : Word) : (sender n w).x=origin n w := rfl

theorem fieldAt (n : Nat) (w : Word) (i : Int) (g : 0≤i) : origin n w i=encoded w i :=
  Link.Ladder.eastward _ _ _ g

theorem initialSentinel (n : Nat) (w : Word) (i : Nat) (g : i%5=3) :
    origin n w i=true ↔ i=endSite w := by
  rw [fieldAt _ _ _ (by omega),unique _ _ g]

theorem inputUnique (n m : Nat) (w v : Word)
    (g : ∀i : Nat,i≤endSite w → origin n w i=origin m v i) : w=v := by
  apply prefixFree
  intro i l
  have a := g _ l
  rwa [fieldAt _ _ _ (by omega),fieldAt _ _ _ (by omega)] at a

theorem loaded (n : Nat) (w : Word) : Binary.Loaded (sender n w) source := by
  apply Eq.trans _ contents
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  change origin n w (↑(compiled w).length+↑i.val)=header.testBit i.val
  rw [fieldAt _ _ _ (by omega)]
  exact top (compiled w) i.val

theorem permanent (n t : Nat) (w : Word) :
    Binary.table (sender n w) 21 ((sender n w).row t)=program :=
  Binary.read _ (loaded n w) t

theorem shared (n : Nat) (w v : Word) (i : Int) (l : i<0) : origin n w i=origin n v i := by
  rw [origin,origin,Link.Ladder.install,Link.Ladder.install]
  split
  · rfl
  rfl

theorem blankEast (n : Nat) (w : Word) (i : Int) (l : ↑(endSite w)+14≤i) :
    origin n w i=false := by
  rw [fieldAt _ _ _ (by omega)]
  exact blank _ _ (by unfold compiled;rw [Fifo.load.length];unfold endSite at *;omega)

theorem west (n : Nat) (w : Word) (i : Int) (l : i<Link.Ladder.bottom n) :
    origin n w i=Rotor.Front.Pair.Compass.stock 0 (i+Link.Ladder.phase n) :=
  Link.Ladder.exterior _ _ _ l

theorem sharedPeriod (n k : Nat) (w v : Word) (i : Int)
    (l : i<Link.Ladder.bottom (n+101*k)) :
    origin (n+101*k) w i=origin n v i :=
  Link.Ladder.commonWest _ _ _ _ _ l

theorem gate (n : Nat) (w : Word) :
    (∃t,alarm (origin n w) t) ↔ ∃j,j≤n ∧ East.probe (East.board (encoded w)) j=true :=
  Link.Ladder.eventually _ _

end Rule30.ForwardLoom.Bobbin.Port
