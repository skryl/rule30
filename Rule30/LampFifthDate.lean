import Rule30.LampLagResult

/-!
The one-site comparison uses the command cell throughout. Four
samples on tick two of the first round select a later change at
site five. All intervening writes are compared on physical rows.
-/
namespace Rule30.Quick.LampFifth

open LampLag (Board Fits lanes inputs all inv moves both low first change)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- Sites 2,3,5,6 of tick two select a tick in the same round. -/
def pick (a b c d : Bool) : Nat :=
  if a then 5 else if b then (if c ^^ d then 4 else 7)
  else if c then (if d then 4 else 3) else 7

def date (u : Row) : Nat := pick (u 2) (u 3) (u 5) (u 6)

def time (x : Nat) : Nat :=
  let y := sweep x 2
  pick (y.testBit 1) (y.testBit 2) (y.testBit 4) (y.testBit 5)

theorem dates (u : Row) : date u=3 ∨ date u=4 ∨ date u=5 ∨ date u=7 := by
  simp only [date,pick]
  repeat' first | split | decide

theorem future (u : Row) : 3≤date u ∧ date u≤7 := by
  rcases dates u with h|h|h|h <;> omega

theorem physical {x : Nat} (p : Ready x) : date (run (row x) 2)=time x := by
  rw [p.partial 2 (by decide)]
  rfl

/-- A change just made by the unedited dynamics. The site index j is
zero based here. Its physical site is 1+j. -/
def changed (x j t : Nat) :=
  (sweep x t).testBit j ^^ (sweep x (t-1)).testBit j

/-- Run the comparison until tick seven, still with the high clock. -/
def before (x j t : Nat) := sweep (sweep x t ^^^ 2^j) (7-t)

def after (x j t : Nat) := Watched.tick false (before x j t)

/-- The comparison keeps both register pairs high and avoids the
third low transfer. The first clause certifies the wall at tick seven. -/
def success (x j t : Nat) :=
  let y := after x j t
  let z := Quick.next y
  !(before x j t).testBit 0 && LampLag.high y && LampLag.high z && !mark z

def works (x j t : Nat) := changed x j t && success x j t

namespace Batch

def select (a b c : Nat) := (a &&& b) ||| (inv a &&& c)

variable {X : Board} {x j : Nat}

theorem select_bit (h : j<lanes) (a b c : Nat) : (select a b c).testBit j =
    if a.testBit j then b.testBit j else c.testBit j := by
  rw [select,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,LampLag.invert h]
  cases a.testBit j <;> simp

theorem final (p : Fits X x j 14) :
    Fits (LampLag.tick false X) (Watched.tick false x) j 13 := by
  intro i l
  cases i with
  | zero =>
    rw [LampLag.tick,Nat.testBit_xor,Nat.testBit_or,p 0 (by decide),p 1 (by decide),
      Watched.tick_zero,LampLag.give]
    simp [localRule]
  | succ i =>
    rw [LampLag.tick,Nat.testBit_xor,Nat.testBit_or,p i (by omega),p _ (by omega),
      p _ (by omega),Watched.tick_next];rfl

end Batch

end Rule30.Quick.LampFifth
