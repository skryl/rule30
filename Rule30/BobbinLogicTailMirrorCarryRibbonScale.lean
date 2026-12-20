import Rule30.BobbinLogicTailMirrorCarryRibbonRun

/-! Short exact substitutions on an unframed binary tape. The last
one has determinant −2 on letter counts. A separate grouped path
contracts both kinds of five-letter packet into a weighted sum. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon.Scale
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

inductive Op
  | swap
  | add
  | mix
deriving DecidableEq, Repr

def subst : Op → Bool → Word
  | .swap,b => [!b]
  | .add,false => [false]
  | .add,true => [false,true]
  | .mix,false => [false,true,false,true]
  | .mix,true => [false,true,false]

def clock : Op → Tape
  | .swap => [1,4,0]
  | .add => [1,4,4,3,0]
  | .mix => [0,2,4,4,4,4,4,4,3,2,4,4,4,1,3,4,4,1,0,4,4,4,4,4,4,4,4,4,1,3,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,3,0]

theorem single (o : Op) (b : Bool) : Sends (clock o) [bit b] (clock o) (tape (subst o b)) := by
  apply Reel.sound
  cases o <;> cases b <;> decide +kernel

theorem layer (o : Op) (w : Word) :
    Sends (clock o) (tape w) (clock o) (tape (w.flatMap (subst o))) := by
  induction w with
  | nil => exact Sends.empty _
  | cons b w ih =>
    rw [List.flatMap_cons,tape,tape,List.map_append]
    exact (single o b).join ih

def run : List Op → Word → Word
  | [],w => w
  | o::ops,w => run ops (w.flatMap (subst o))

theorem perform (ops : List Op) (w : Word) :
    Sends (ops.flatMap clock) (tape w) (ops.flatMap clock) (tape (run ops w)) := by
  induction ops generalizing w with
  | nil => exact ⟨rfl,rfl⟩
  | cons o ops ih => exact (layer o w).thenRun (ih _)

def divider : Tape := [0,4,4,4,4,4,4,4,4,3,4,3,4,4,4,4,4,4,4,4,4,4,4,1,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,2,4,3,4,4,1,1,1,4,4,0,1,0,3,1,1,2,4,4,1,0,4,4,1,3,4,4,4,4,4,4,4,4,3,3,1,0]
def packet (b : Bool) : Word := List.replicate 5 b
def weight (b : Bool) := if b then 1 else 2
def sum (w : Word) := (w.map weight).sum
def bundle (w : Word) := w.flatMap packet

theorem five (b : Bool) :
    Sends divider (tape (packet b)) divider (Ports.zeros (weight b)) := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem grouped (w : Word) :
    Sends divider (tape (bundle w)) divider (Ports.zeros (sum w)) := by
  induction w with
  | nil => exact Sends.empty _
  | cons b w ih =>
    rw [bundle,List.flatMap_cons,tape,List.map_append,sum,List.map_cons,List.sum_cons,
      Ports.zeros,Action.rep.add]
    exact (five b).join ih

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon.Scale
