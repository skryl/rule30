import Rule30.CyclicScanHornRepairPops
import Rule30.CyclicScanHornSirenWrite

/-! A seven-command register program with a third internal state for the live damaged flag. Only the outgoing second active child of 0010 returns it to the ordinary live state. -/
namespace Rule30.CyclicScan.HornRepair
open HiddenTile.Holly (Phase data cost)
open HiddenTile.Holly.Home.Nine hiding yes blank
open Rotor.Front.Pair.Compass.Siren (flag)
set_option Elab.async false

open Key Mode Edit Test

def before : Key → Mode → Phase
  | boot,no => 4
  | boot,_ => 1
  | Key.blank,yes => 0
  | Key.blank,no => 5
  | Key.blank,hurt => 2
  | fire,yes => 6
  | fire,no => 2
  | fire,hurt => 5
  | plainKey,yes => 0
  | plainKey,no => 1
  | plainKey,hurt => 5

def afterWrite : Key → Mode → Phase
  | boot,no => 3
  | boot,_ => 0
  | Key.blank,yes => 8
  | Key.blank,no => 2
  | Key.blank,hurt => 5
  | fire,yes => 4
  | fire,no => 5
  | fire,hurt => 2
  | plainKey,yes => 8
  | plainKey,no => 0
  | plainKey,hurt => 2

def op : Nat → Op
  | 2 => ⟨false,[],[0,2,0],by decide⟩
  | 7 => ⟨false,[0],[2,0],by decide⟩
  | 11 => ⟨false,[2],[0,0],by decide⟩
  | 13 => ⟨false,[0,2],[0],by decide⟩
  | 16 => ⟨false,[0,0,2],[],by decide⟩
  | 24 => ⟨true,[0],[2],by decide⟩
  | 27 => ⟨true,[2],[0],by decide⟩
  | 28 => ⟨true,[0,0,0,0],[],by decide⟩
  | k => HornSiren.op k

def link : Key → Key → Nat × Nat
  | boot,Key.blank => (0,23)
  | Key.blank,Key.blank => (3,23)
  | Key.blank,fire => (7,28)
  | Key.blank,plainKey => (2,30)
  | plainKey,Key.blank => (27,3)
  | plainKey,fire => (11,5)
  | fire,Key.blank => (2,13)
  | fire,fire => (4,2)
  | _,_ => (0,0)

def valid : Key → Key → Bool
  | boot,Key.blank | Key.blank,Key.blank | Key.blank,fire | Key.blank,plainKey
  | plainKey,Key.blank | plainKey,fire | fire,Key.blank | fire,fire => true
  | _,_ => false

def allowed (q r : Key) (m : Mode) : Bool :=
  valid q r && decide (m≠hurt ∨ (q≠boot ∧ (q≠fire ∨ r=fire)))

def reset (q : Key) (m : Mode) : Mode := if q=fire ∧ m=hurt then yes else m

def emit (i : Phase) := effect (op 23) (effect (op 24) (effect (op 0) i))
def back (q r : Key) (i : Phase) :=
  effect (op (link q r).2) (effect (op (link q r).1) (effect (op 16) i))

set_option maxRecDepth 8000
set_option maxHeartbeats 15000000

theorem generated (q : Key) (m : Mode) :
    emit (before q m)=afterWrite q m := by
  cases q <;> cases m <;> decide +kernel

theorem returned (q r : Key) (m : Mode) (h : allowed q r m=true) :
    back q r (effect (op 26) (afterWrite q m))=before r (reset q m) := by
  cases q <;> cases r <;> cases m <;> first | contradiction | decide +kernel

theorem screened (q r : Key) :
    cost (op (link q r).1).pre<5 ∧ cost (op (link q r).2).pre<5 := by
  cases q <;> cases r <;> decide +kernel

theorem sensed (q : Key) (m : Mode) :
    active (op 16) (effect (op 26) (afterWrite q m)) ↔ send q m=flag := by
  cases q <;> cases m <;> decide +kernel

theorem liveHead (q : Key) (m : Mode) :
    (data (before q m)).testBit 5=on q m := by
  cases q <;> cases m <;> decide +kernel

end Rule30.CyclicScan.HornRepair
