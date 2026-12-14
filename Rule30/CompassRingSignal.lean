import Rule30.CompassRingSuffix
import Rule30.WatchHeadPilotSerial

/-!
The head bit, emptiness, and the three possible marked-one
conditions each have a single raw site at every launch. No storage
address, phase arithmetic or clock count is needed to read them.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open Pulse (Word)
open HeadPilot (q live)

def cell (s : Nat) (i : Int) := HeadPilot.tail (i+110*↑(32*s+1:Nat))

theorem residueCell (s : Nat) (i : Int) (h : 7≤i) :
    live s i=cell (s%13) i := by
  rw [live,HeadPilot.rotate _ _ h,cell,HeadPilot.tail,HeadPilot.tail,
    show ((i+110*↑(32*s+1:Nat)-7)%143).toNat=
      ((i+110*↑(32*(s%13)+1:Nat)-7)%143).toNat by omega]

theorem arrival (j : Nat) (w : Word) (i : Int) (h : 7≤i) :
    row j w i=cell (label j w.head?) i := by
  rw [row,residueCell _ _ h,residue]

theorem empty (j : Nat) (w : Word) : row j w 2=w.isEmpty := by
  rw [row,HeadPilot.zero,residue]
  cases w with
  | nil => rw [List.head?_nil,emptyLabel];rfl
  | cons b w =>
    rw [List.head?_cons,label]
    have : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
    rcases this with h|h|h <;> rw [h] <;> cases b <;> rfl

theorem data (j : Nat) (w : Word) :
    row j w 142=decide (w.head?=some true) ∧
      row j w 15=decide (w.head?=some false) := by
  rw [arrival _ _ _ (by decide),arrival _ _ _ (by decide),label]
  have : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  generalize w.head?=v
  cases v with
  | none => rcases this with h|h|h <;> rw [h] <;> decide
  | some b => rcases this with h|h|h <;> rw [h] <;> cases b <;> decide

theorem fires (j : Nat) (w : Word) :
    row j w 69=decide (j%3=0 ∧ w.head?=some true) ∧
      row j w 85=decide (j%3=1 ∧ w.head?=some true) ∧
      row j w 119=decide (j%3=2 ∧ w.head?=some true) := by
  rw [arrival _ _ _ (by decide),arrival _ _ _ (by decide),arrival _ _ _ (by decide),label]
  have : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  generalize w.head?=v
  cases v with
  | none => rcases this with h|h|h <;> rw [h] <;> decide
  | some b => rcases this with h|h|h <;> rw [h] <;> cases b <;> decide

end Rule30.Rotor.Front.Pair.Compass.Ring
