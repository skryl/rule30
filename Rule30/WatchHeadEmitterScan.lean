import Rule30.WatchHeadEmitterBand

/-!
Pop and append use the physical bands of the active orbit.
Their correctness follows by comparing observations with the
period-fifteen ROM calculation at the same logical precision.
-/
namespace Rule30.HeadEmitter
open HeadRom (Deck Counts table)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (someUpTo anyBound)

def popAt (c : Bool) (x : Row) (j t : Nat) :=
  !x 12 && ((q c).clear (5*j) x && x ((q c).tap (5*j))) &&
    (q c).firstAt x ((q c).clear (5*(j+1))) t

def terminalAt (c : Bool) (x : Row) (k t : Nat) :=
  !(q c).clear (5*k) x && (q c).firstAt x ((q c).clear (5*k)) t && (q c).after x t 12

def cyclesAt (c : Bool) (j : Nat) : Nat → Row → Nat → Bool
  | 0, _, t => decide (t=0)
  | n+1, x, t => someUpTo t fun a =>
    (q c).firstAt x (fun y => (q c).matchesAt y x (5*j)) a &&
      cyclesAt c j n ((q c).after x a) (t-a)

def writeAt (c : Bool) (x : Row) (a : Option Counts) (t : Nat) :=
  match a with
  | none => decide (t=0)
  | some p =>
    if x 12 then someUpTo t fun j =>
      ((q c).clear (5*j) x && x ((q c).tap (5*j))) && cyclesAt c j p.fresh x t
    else someUpTo t fun k =>
      (someUpTo t fun u => terminalAt c x (k+1) u) && cyclesAt c k p.suffix x t

theorem pop (c : Bool) (d : Deck) (s j t : Nat) :
    popAt c (live c d s) j t=true ↔ HeadRom.Pop (HeadRom.live d s) j t := by
  rw [←HeadRom.checkedPop,popAt,HeadRom.popAt,light,hits,firstClear]

theorem terminal (c : Bool) (d : Deck) (s k t : Nat) :
    terminalAt c (live c d s) k t=HeadRom.terminalAt (HeadRom.live d s) k t := by
  rw [terminalAt,HeadRom.terminalAt,tick,HeadRom.tick,light,aligned,firstClear]

theorem cycles (c : Bool) (d : Deck) (j n s t : Nat) :
    cyclesAt c j n (live c d s) t=HeadRom.cyclesAt j n (HeadRom.live d s) t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    simp only [cyclesAt,HeadRom.cyclesAt,firstReturn,tick,HeadRom.tick,ih]

theorem writing (c : Bool) (d : Deck) (j : Nat) (w v : Word) (t : Nat) :
    writeAt c (row c d j w) (table v) t=true ↔ t=HeadRom.duration j w v := by
  rw [←HeadRom.timed d,←HeadRom.checkedWrite,row,HeadRom.row]
  cases table v with
  | none => rfl
  | some a =>
    rw [writeAt,HeadRom.writeAt,light]
    split
    · simp only [hits,cycles]
    simp only [terminal,cycles]

theorem afterPop (c : Bool) (d : Deck) (j : Nat) (b : Bool) (w : Word) :
    after (row c d j (b::w)) (HeadRom.cost j b w)=row c d (j+1) w := by
  rw [after,row,advance,(HeadRom.popRank ..).2.2,row]

theorem write (c : Bool) (d : Deck) (j : Nat) (w v : Word) :
    after (row c d j w) (HeadRom.duration j w v)=row c d j (w++v) := by
  rw [after,row,advance,HeadRom.appended,row]

end Rule30.HeadEmitter
