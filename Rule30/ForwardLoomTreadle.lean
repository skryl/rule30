import Rule30.HiddenTileHollyNineProgram
import Rule30.ForwardLoomBraidScanGate

/-! A fixed-site streaming transducer for two Rule 110 updates. A block
depends on one fresh raw bit. The station returns the two generated bits
and enough raw history for the next overlapping neighborhood. -/
namespace Rule30.ForwardLoom.Treadle
open HiddenTile.Holly (Phase data width cost)
open HiddenTile.Holly.Home.Nine
open Braid.Scan (rule110)

structure Four where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving Repr, DecidableEq

def empty : Four := ⟨false,false,false,false⟩
def Four.push (q : Four) (e : Bool) : Four := ⟨q.b,q.c,q.d,e⟩
def Four.old (q : Four) := rule110 q.a q.b q.c
def Four.young (q : Four) := rule110 q.b q.c q.d
def Four.fresh (q : Four) (e : Bool) := rule110 q.c q.d e
def Four.answer (q : Four) (e : Bool) := rule110 q.old q.young (q.fresh e)

def station (q : Four) : Phase := [1,3,7,6,5,0,7,8,1,3,7,6,5,0,4,2][
  8*q.a.toNat+4*q.b.toNat+2*q.c.toNat+q.d.toNat]!

def issue : Bool → List Nat
  | false => [3,2,6,1,6,3,4,6,4,6,1,0]
  | true  => [3,2,6,4,6,6,0,8,0,2,0,0]
def shift : Bool → List Nat
  | false => [2,4,6,4,4,1,0,0,0,0]
  | true  => [4,2,6,0,2,8,6,8,2,0]
def gate := [4,3,8]
def lights (b : Bool) := if b then [5,5,5,5] else [0,0,0,0]
def block (b e : Bool) := issue e ++ (gate ++ (lights b ++ shift e))
def word (q : Four) (e : Bool) := exec (issue e) (station q)
def out (q : Four) (e : Bool) := exec gate (word q e)

def slot (i : Phase) : Nat := [2,0,0,1,0,0,3,0,0][i.val]!

theorem size : ∀b e : Bool,(block b e).length=29 := by decide +kernel
theorem lengthIssue : ∀e : Bool,(issue e).length=12 := by decide +kernel
theorem lengthShift : ∀e : Bool,(shift e).length=10 := by decide +kernel
theorem lengthLights : ∀b : Bool,(lights b).length=4 := by decide +kernel

theorem dist (a b : List Nat) (i : Phase) : exec (a++b) i=exec b (exec a i) := by
  induction a generalizing i with
  | nil => rfl
  | cons u a ih => rw [List.cons_append,exec,ih,exec]

end Rule30.ForwardLoom.Treadle
