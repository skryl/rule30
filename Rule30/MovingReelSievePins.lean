import Rule30.MovingReelSieveColumn

/-!
A nine-bit emission and two successively thinned streams on
neighboring sites. All three output clocks run every eleven ticks.
-/
namespace Rule30.MovingReel.Sieve
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback (wall)
open Rotor.Front.Pair.Compass.Queue.Flare (lit)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track (emit)

def Tip (y : Row) := ∀j> (-17:Int),j<6 → y j=wall j
def program : Word := [true,true,true,true,true,false,false,false,false]
def slot (i : Nat) (b : Bool) : Slot := if b then some ⟨i%4,by omega⟩ else none
def posOf (s : Slot) := (s.getD 0).val
def count (s : Slot) := (emit program s.isSome).length

def one (z : Row) (i : Nat) := run z (11*i+5) (-17)
def two (z : Row) (i : Nat) := run z (11*i+7) (-15)
def three (z : Row) (i : Nat) := run z (11*i+9) (-13)

def Output (z : Row) (k n : Nat) (b : Bool) :=
  one z k=b ∧ two z k=(b && decide (n%2=0)) ∧ three z k=(b && decide (n%4=2))

variable {s : Slot} {y z : Row} {i t k : Nat}

theorem Tip.pair (a : Tip y) (s : Slot) (l : i≤22) :
    Sieve.pair s y i=Sieve.pair s wall i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Sieve.pair,Sieve.pair,ih (by omega),a _ (by unfold site;omega) (by unfold site;omega)]

theorem Tip.cell (a : Tip y) (s : Slot) (l : i≤22) (h : t<ticks s) :
    Sieve.cell s y i t=Sieve.cell s wall i t := by
  rw [Sieve.cell,Sieve.cell,if_pos h,if_pos h,a.pair _ l]

private theorem front (s : Slot) (i : Fin 22) :
    cell s wall i.val 0=wall (site i.val) := by cases s <;> decide +revert +kernel

theorem Tip.push (a : Tip y) (s : Slot) : Tip (Sieve.push s y) := by
  intro j l h
  have q := front s ⟨(5-j).toNat,by omega⟩
  dsimp only at q
  rw [Sieve.push,if_pos h,a.cell _ (by omega) (pos _),q,show site (5-j).toNat=j by unfold site;omega]

theorem width (s : Slot) : ticks s=11*count s := by cases s <;> rfl

private theorem samples (s : Slot) (i : Fin 9) (l : i.val<count s) :
    let b := cell s wall 22 (11*i.val+5)
    let n := posOf s+i.val
    (emit program s.isSome)[i.val]?=some b ∧
    cell s wall 20 (11*i.val+7)=(b && decide (n%2=0)) ∧
    cell s wall 18 (11*i.val+9)=(b && decide (n%4=2)) := by
  cases s <;> decide +revert +kernel

theorem Ready.samples (f : Ready z (push s y)) (a : Tip y) (l : k<count s) :
    (emit program s.isSome)[k]?=some (one z k) ∧
    Output z k (posOf s+k) (one z k) := by
  have r : 11*k+9<ticks s := by rw [width];omega
  have e : count s≤9 := by cases s <;> simp [count,emit,program]
  have q := Sieve.samples s ⟨k,by omega⟩ l
  rw [Output,one,two,three,←show site 22=(-17) by decide,←show site 20=(-15) by decide,
    ←show site 18=(-13) by decide,(f.along (by omega)).left,(f.along (by omega)).left,
    (f.along (by omega)).left,a.cell _ (by decide) (by omega),a.cell _ (by decide) (by omega),
    a.cell _ (by decide) (by omega)]
  exact ⟨q.1,rfl,q.2⟩

private theorem dark (s : Slot) (t : Fin 99) (l : t.val<ticks s) :
    ¬(cell s wall 7 t.val=false ∧ cell s wall 6 t.val=false ∧
      cell s wall 5 t.val=true ∧ cell s wall 4 t.val=true) := by
  cases s <;> decide +revert +kernel

theorem Ready.dark (f : Ready z (push s y)) (a : Tip y) (h : t<ticks s) :
    ¬lit (run z t) := by
  have r : ticks s≤99 := by cases s <;> simp [ticks]
  have q := (f.along (Nat.le_of_lt h)).left
  rw [lit,←show site 7=(-2) by decide,←show site 6=(-1) by decide,
    ←show site 5=0 by decide,←show site 4=1 by decide,q,q,q,q,
    a.cell _ (by decide) h,a.cell _ (by decide) h,a.cell _ (by decide) h,a.cell _ (by decide) h]
  exact Sieve.dark s ⟨t,by omega⟩ h

end Rule30.MovingReel.Sieve
