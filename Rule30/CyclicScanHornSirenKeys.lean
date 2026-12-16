import Rule30.CyclicScanHornSirenPops
import Rule30.HiddenTileHollyNineProgram

/-! Seven stationary Nine instructions per pop. The first three always use the same physical emitter. Next come two fixed sensor instructions. The last pair recodes the surviving bit for the next command. -/
namespace Rule30.CyclicScan.HornSiren
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key
set_option Elab.async false

def before (q : Key) (b : Bool) : Phase :=
  match q with
  | one => if b then 1 else 0
  | both => if b then 2 else 4
  | Key.low => if b then 0 else 6
  | badge => if b then 3 else 0
  | Key.second => if b then 0 else 2

def afterWrite (q : Key) (b : Bool) : Phase :=
  match q with
  | one => if b then 7 else 4
  | both => if b then 0 else 3
  | Key.low => if b then 4 else 6
  | badge => if b then 2 else 4
  | Key.second => if b then 4 else 0

def op : Nat → Op
  | 1 => ⟨false,[],[0,0,2],by decide⟩
  | 3 => opcode 6
  | 4 => ⟨false,[],[2,0,0],by decide⟩
  | 5 => opcode 1
  | 6 => ⟨false,[0],[0,2],by decide⟩
  | 8 => opcode 2
  | 9 => ⟨false,[0,0],[2],by decide⟩
  | 10 => opcode 3
  | 12 => opcode 4
  | 14 => ⟨false,[2,0],[0],by decide⟩
  | 15 => opcode 5
  | 20 => opcode 8
  | 21 => ⟨true,[],[0,2],by decide⟩
  | 22 => ⟨true,[],[2,0],by decide⟩
  | 23 => ⟨true,[0],[0,0,0],by decide⟩
  | 25 => ⟨true,[0,0],[0,0],by decide⟩
  | 26 => ⟨true,[0,0,0],[0],by decide⟩
  | 30 => ⟨true,[2,0],[],by decide⟩
  | _ => opcode 0

def idOf : Key → Nat
  | one => 0
  | both => 1
  | Key.low => 2
  | badge => 3
  | Key.second => 4

/-- The row and column of this table specify two pairs of possibilities.
Neither axis refers to the physical input bit. -/
def link (q r : Key) : Nat × Nat :=
  ([(10,3),(4,20),(8,25),(5,30),(8,10),
    (5,20),(10,3),(8,22),(5,6),(12,25),
    (0,20),(8,23),(8,0),(0,6),(10,5),
    (5,21),(10,23),(0,3),(0,12),(8,23),
    (12,25),(1,14),(10,9),(12,1),(8,0)] : List (Nat × Nat))[5*idOf q+idOf r]!

def emit (i : Phase) := effect (op 25) (effect (op 26) (effect (op 5) i))

def back (q r : Key) (i : Phase) :=
  effect (op (link q r).2) (effect (op (link q r).1) (effect (opcode 5) (effect (op 26) i)))

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

theorem generated (q : Key) (b : Bool) :
    emit (before q b)=afterWrite q b := by
  cases q <;> cases b <;> decide +kernel

theorem returned (q r : Key) (b : Bool) :
    back q r (afterWrite q b)=before r b := by
  cases q <;> cases r <;> cases b <;> decide +kernel

theorem screened (q r : Key) :
    cost (op (link q r).1).pre<5 ∧ cost (op (link q r).2).pre<5 := by
  cases q <;> cases r <;> decide +kernel

theorem sensed (q : Key) (b : Bool) :
    effect (op 26) (afterWrite q b)=4 ↔ send q b=flag := by
  cases q <;> cases b <;> decide +kernel

theorem liveHead (q : Key) (b : Bool) :
    (data (before q b)).testBit 7=(!on q b) := by
  cases q <;> cases b <;> decide +kernel

end Rule30.CyclicScan.HornSiren
