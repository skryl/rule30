import Rule30.BobbinLogicTailMirrorCarryRibbonData

/-! The ten-sweep step acts simultaneously on a finite list of
arbitrary binary words and conditional continuations. The low bit is
the one position selector for every operation. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 670000

inductive Piece
  | literal (w : Word)
  | expand (w : Word)
  | write (f : Bool → Tape)

def lay : Piece → Tape
  | .literal w => tape w
  | .expand w => fertilize w
  | .write f => data f

def get (b : Bool) : Piece → Tape
  | .literal w => tape w
  | .expand w => tape (if b then fib w else w)
  | .write f => f b

theorem block (b : Bool) (piece : Piece) :
    Sends (dock b) (lay piece) (dock b) (get b piece) := by
  cases piece with
  | literal w => exact hold _ _
  | expand w => exact plant _ _
  | write f => exact putData _ _

theorem sequence (b : Bool) (v : List Piece) :
    Sends (dock b) (v.flatMap lay) (dock b) (v.flatMap (get b)) := by
  induction v with
  | nil => exact Sends.empty _
  | cons a v ih => exact (block b a).join ih

def first (r : Bank) (v : List Piece) (f : Bool → Digit) :=
  State.mk 0 (r.data++init++v.flatMap lay++done f)
def last (r : Bank) (v : List Piece) (f : Bool → Digit) :=
  State.mk (f r.low) (ones r.units++v.flatMap (get r.low))
def word (r : Bank) (v : List Piece) (f : Bool → Digit) :=
  Energy.literal 0 (first r v f).ones

theorem run (r : Bank) (v : List Piece) (f : Bool → Digit) :
    turns (first r v f) 10=last r v f := by
  have y := ((bank r).join (sequence r.low v)).join (terminal r.low f)
  have e := Scale.closes (p:=0) (q:=f r.low)
    (a:=r.data++init++v.flatMap lay++done f) (i:=path r.low)
    (by rw [y.1];cases r.low <;> rfl)
  rw [y.2,show (path r.low).length=10 by cases r.low <;> rfl,List.append_nil] at e
  exact e

theorem observed (r : Bank) (v : List Piece) (f : Bool → Digit) :
    let w := word r v f
    read w (stamp w 10)=last r v f := by
  dsimp only
  rw [Fifo.exact,word,Energy.install]
  exact run _ _ _

theorem halt (r : Bank) (v : List Piece) (f : Bool → Digit) :
    (∃t,line source (word r v f) t=[]) ↔ drains (last r v f) := by
  rw [Fifo.halt,word,Energy.install,Depth.drop _ 10]
  change drains (turns (first r v f) 10) ↔ _
  rw [run]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon
