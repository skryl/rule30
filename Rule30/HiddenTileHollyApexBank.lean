import Rule30.ForwardLoomBobbinLogic
import Rule30.HiddenTileHollyApexClear

/-! A four-slot Bobbin queue stored in one stationary Apex register.
At each return the front X/Y record is swapped and appended. All
four input bits and the appended bit appear simultaneously as cells. -/
namespace Rule30.TagRelay.Apex.Bank
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin (source consume five)
open ForwardLoom.Bobbin.Logic (bit)
open Fir (view)
open Rule30.Packet (Has evolve)
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def a (v : Nibble) := v.val.testBit 0
def b (v : Nibble) := v.val.testBit 1
def c (v : Nibble) := v.val.testBit 2
def d (v : Nibble) := v.val.testBit 3

def label (p q r s : Bool) : Nibble :=
  ⟨p.toNat+2*q.toNat+4*r.toNat+8*s.toNat,by
    cases p <;> cases q <;> cases r <;> cases s <;> decide⟩
def queue (v : Nibble) : Word := bit (a v) ++ bit (b v) ++ bit (c v) ++ bit (d v)
def push (v : Nibble) (e : Bool) := label (b v) (c v) (d v) e
def rotate (v : Nibble) := push v (!a v)
def turn (v : Nibble) : Nat → Nibble
  | 0 => v
  | k+1 => rotate (turn v k)

theorem independent (p q r s : Bool) : a (label p q r s)=p ∧ b (label p q r s)=q ∧
    c (label p q r s)=r ∧ d (label p q r s)=s := by decide +revert +kernel

theorem shifts (v : Nibble) : consume (queue v)=queue (rotate v) := by
  decide +revert +kernel

theorem sourceRun (v : Nibble) (k : Nat) :
    line source (queue v) (5*k)=queue (turn v k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [five,ih,shifts,turn]

theorem round (v : Nibble) : a (turn v 1)=b v ∧ a (turn v 2)=c v ∧ a (turn v 3)=d v ∧
    a (turn v 4)=(!a v) ∧ turn v 8=v := by decide +revert +kernel

def phase (v : Nibble) : Nibble := [0,4,13,11,9,1,3,15,10,12,2,7,14,6,5,8][v.val]!
def value (i : Nibble) : Nibble := [0,5,10,6,1,14,13,11,15,4,8,3,9,2,12,7][i.val]!

theorem inverse (v : Nibble) : value (phase v)=v ∧ phase (value v)=v := by
  decide +revert +kernel

def script : Rule30.TagRelay.Sixteen.Switch.Program :=
  [.spin 5,.wide true,.spin 5,.wide false,.spin 11,.wide true,.wide true,
   .spin 13,.wide false,.spin 8,.key false,.spin 1]
def period := 35384
def issue := Bridge.drive script

theorem duration : Bridge.date script=period := rfl
theorem action (v : Nibble) : Bridge.station script (phase v)=phase (rotate v) := by
  decide +revert +kernel

variable {x y : Row} {v : Nibble}

theorem advance (g : Ready x (issue y) (phase v)) :
    Ready (run x period) y (phase (rotate v)) := by
  have z := Bridge.send script g
  rwa [action,duration] at z

theorem bits (v : Nibble) :
    let w := evolve (pulse (phase v)) 1
    w.testBit 126=a v ∧ w.testBit 186=b v ∧ w.testBit 283=c v ∧
    w.testBit 279=d v ∧ w.testBit 112=(!a v) := by decide +revert +kernel

def Cells (x : Row) (v : Nibble) :=
  x (-518)=a v ∧ x (-458)=b v ∧ x (-361)=c v ∧ x (-365)=d v ∧ x (-532)=(!a v)

theorem raw (p : Rule30.TagRelay.Sixteen.Switch.Program)
    (g : Ready x (Bridge.drive p y) (phase v)) : Cells (run x 663) v := by
  have q : Has (start x) 0 400 (pulse (phase v)) := fun j l => ((launch
    (y:=Cross.reader.arm plan west (Bridge.gap p)
      (Cross.supply (Rule30.TagRelay.Sixteen.Switch.issue p (Lift.supply y)))) g).2 j l).symm
  have h := q.after (m:=398) 1 (by decide)
  have u := bits v
  dsimp only at u
  rw [h 126 (by decide),h 186 (by decide),h 283 (by decide),h 279 (by decide),
      h 112 (by decide)] at u
  simp only [start,Fir.view_run,view,←run_add] at u
  exact u

theorem read (g : Ready x (issue y) (phase v)) : Cells (run x 663) v := raw script g

end Rule30.TagRelay.Apex.Bank
