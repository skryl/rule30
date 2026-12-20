import Rule30.BobbinLogicTailMirrorLatch
import Rule30.BobbinLogicReturnCallsCell

/-! Two complementary pairs surround a fixed middle word. The first
sweep translates it by the number of true inputs. The pressure from
the other pair restores a common phase on all four cases. Each gate
emits a single stored high for true and no highs for false. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 3500000

inductive Op where | and | nand | xor | nor
deriving DecidableEq

def eval : Op → Bool → Bool → Bool
  | .and,a,b => a&&b
  | .nand,a,b => !(a&&b)
  | .xor,a,b => a^^b
  | .nor,a,b => !(a||b)

def script : Op → Tape
  | .nor => [0,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,0,3]
  | .and => [3,0,3,3,3,3,0,3,3,3,3,3,3,3,0,3,3,3,3,3,3,0,3,3,0,3,3,3,3,3,3,3,3,3,0,3]
  | .nand => [3,0,3,3,3,3,3,3,0,3,3,3,3,3,3,0,3,3,3,0,3,3,3,3,3,3,0,3,3,3,3,3,3,0,3,3,3,3,3,3,0,3]
  | .xor => [3,3,3,0,3,3,0,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,0,3,3,3,0,3,3,3,0,3,3,3,3,3]

def before : Op → Tape
  | .nor => [0,4,4,1,2,4,1,3,4,3,3,1,1,1,1,1,1]
  | .and => [0,4,1,2,4,4,4,4,0,4,3,4,1,0,1,1,1]
  | .nand => [0,3,0,4,4,0,4,1,2,4,4,3,2,2,0,1,1]
  | .xor => [0,0,1,4,4,0,1,3,4,1,3,3,2,2,2,1,1]

def after : Op → Tape
  | .nor => [2,4,4,1,0,4,1,0,4,3,4,2,1,1,1,1,1]
  | .and => [2,0,2,4,4,4,4,4,0,0,3,0,2,1,1,1,1]
  | .nand => [2,0,1,0,4,0,1,1,1,4,4,3,3,3,2,1,1]
  | .xor => [2,1,3,0,0,0,2,3,4,1,2,4,3,3,3,2,1]

def center (op : Op) (a b : Bool) :=
  rail a++rail b++script op++rail (!b)++rail (!a)

theorem execute (op : Op) (a b : Bool) :
    Sends (before op) (center op a b) (after op) (Cell.bit (eval op a b)) := by
  apply Reel.sound
  cases op <;> cases a <;> cases b <;> decide +kernel

/-- A separate three-sweep mask on a five-high population. -/
def group (d : Digit) (x : Bool) := if x then List.replicate 5 d else []
def guard (a b : Bool) :=
  (if a then [2] else [])++group 0 b++(if a then [2,2,2,2] else [])

theorem mask (a b : Bool) :
    Sends [2,1,1] (guard a b) [2,1,1] (group 2 ((!a)&&b)) := by
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
