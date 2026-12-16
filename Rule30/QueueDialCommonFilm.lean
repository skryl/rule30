import Rule30.QueueDialCommon

/-!
One 58-cell eastward strip over an entire period of ordinary
ticks. The phase mark uses no cells at offsets 0, 6, or 17.
Those three are reserved for the raw votes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Common
open Vote (Bits)
open Watched.Control.Motion.Vault (Ray.walk)
open Plan.Packed (ones)

def seed := 0x35f38f6453ba8bb
def span := 2^22
def grid := Fast.Film.grid seed 58 22

def template (b c : Bool) : Nat :=
  if b then (if c then 0x35f6f5ee5d3a6bd else 0x35f6f5ee5d0c78d)
  else (if c then 0x35f6f5ee5d3a6c3 else 0x35f6f5ee5d0c7f1)

def reserved (i : Nat) := i==0 || i==6 || i==17
def guardCells := (List.range 58).filter fun i => !reserved i
def film (i : Nat) := grid.col (59-i)
def column (w i : Nat) := if w.testBit i then film i else ones span ^^^ film i

def times (w : Nat) : List Nat → Nat
  | [] => ones span
  | i::xs => column w i &&& times w xs

def date (a b c : Bool) := launch ⟨a,b,c⟩%span
def expected (b c : Bool) := 2^date false b c ||| 2^date true b c

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

theorem equations : grid.table 58=true := by decide +kernel

theorem matchesGuard (b c : Bool) :
    times (template b c) guardCells=expected b c := by
  cases b <;> cases c <;> decide +kernel

theorem agrees (b c : Bool) :
    let q := expected b c
    let r := 2^date false b c
    q &&& film 0=r ∧ q &&& film 6=(if b then 0 else q) ∧
      q &&& film 17=(if c then q else 0) := by
  cases b <;> cases c <;> decide +kernel

theorem reaches : Ray.walk seed 2772816=0x35f6f5ee5d0c78d :=
  Fast.Film.verify (w:=58) (n:=22) (by decide +kernel)

theorem returns : Ray.walk 0x35f6f5ee5d0c78c (2^21)=0x35f6f5ee5d0c78d :=
  Fast.Film.verify (w:=58) (n:=22) (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Common
