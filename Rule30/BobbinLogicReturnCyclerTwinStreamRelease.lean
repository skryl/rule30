import Rule30.BobbinLogicReturnCyclerTwinStreamCount
import Rule30.BobbinLogicReturnCyclerTwinStreamSize

/-! Both live labels reduce to a single three on exactly the same
phase history. They disappear, so the size of the generated bank
becomes the entering phase of a freely specified final program. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

def collapse : Tape := [0,4,2,4,4,4,4,4,4,3,2,4,4,4,1,3,4,4,1,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,1,3,4,4,4,4,4,1,4,4,4,4,4,3,3,2,4,4,4,4,4,4,3,3,0]

def endWord (d : Tape) := Drift.convert collapse (collapse.tail++[0]) d

theorem merge (b : Bool) : Sends collapse [numeral b] collapse [3] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem sweepBank (v : Word) :
    Sends collapse (bank v) collapse (Drift.shifts v.length) := by
  induction v with
  | nil => exact Sends.empty _
  | cons b v ih =>
    rw [List.length_cons,Drift.shifts,List.replicate_succ]
    exact (merge b).join ih

theorem trains (d : Tape) (v : Word) :
    turns ⟨0,bank v++endWord d⟩ 63=⟨0,Drift.shifts v.length++d⟩ := by
  have b : Sends collapse (endWord d) (collapse.tail++[0]) d :=
    Drift.realizes _ _ _ rfl
  have i := (sweepBank v).join b
  have h := Scale.closes (p:=0) (i:=collapse) (q:=0)
    (a:=bank v++endWord d) (by rw [i.1];rfl)
  rw [i.2] at h
  exact h

theorem handoff (d : Tape) (v : Word) :
    turns ⟨0,bank v++endWord d⟩ 64=turns ⟨phase v.length,d⟩ 1 := by
  rw [show 64=63+1 from rfl,turns,trains,turn,send.append,Drift.moved]
  change pre [] (send (0+phase v.length) d)=send (phase v.length) d
  rw [(show ∀i : Digit,0+i=i by decide)]
  rfl

def boot (d : Tape) (v w : Word) := install (endWord d) v w

def result (d : Tape) (v w : Word) := State.mk (phase (run v w).length) d

theorem launch (d : Tape) (v w : Word) :
    turns (scan 0 (boot d v w)) (5*w.length+64)=turns (result d v w) 1 := by
  rw [boot,scanInput,turns.add,(available _ _).finish,handoff]
  rfl

theorem continues (d : Tape) (v w : Word) (k : Nat) :
    let x := boot d v w
    read x (stamp x (5*w.length+64+k))=turns (result d v w) (1+k) := by
  dsimp only
  rw [Fifo.exact,turns.add,launch,turns.add _ 1]

theorem drainsIff (d : Tape) (v w : Word) :
    (∃n,line source (boot d v w) n=[]) ↔ drains (result d v w) := by
  rw [Fifo.halt,Depth.drop _ (5*w.length+64),launch,←Depth.drop]

theorem endSize (d : Tape) : (endWord d).length≤1966080+30*d.length := by
  have i := Drift.size collapse (collapse.tail++[0]) d rfl
  change (endWord d).length≤1966080+30*d.length at i
  exact i

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
