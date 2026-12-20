import Rule30.BobbinLogicReturnTransferExit
import Rule30.ForwardLoomBobbinDuetReset

/-! Read the transferred value in the ordinary unary register. The
change of cut is made by actual commands on the same source orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
open Action (act below rep)
open Drift (Sends)
open Duet (Reach)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

def route : Tape := [4,4,4,4,4,4,4,4,4,4,4,3,3,4]
def produced (k : Nat) := rep [1,2] k

theorem move (k : Nat) : send 4 (Scale.unary k)=⟨4,produced k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Scale.unary,rep,send.append,←Scale.unary,show send 4 [4]=⟨4,[1,2]⟩ by rfl]
    change pre [1,2] (send 4 (Scale.unary k))=_
    rw [ih];rfl

theorem recover (k : Nat) : Sends route (produced k) route (Scale.unary k) := by
  apply Scale.copies
  apply Reel.sound
  decide +kernel

def trailer (a : Tape) : State := ⟨4,Drift.command 4 route a⟩

theorem restored (a : Tape) (k : Nat) :
    Reach ⟨4,Scale.unary k++(trailer a).ones⟩ (Scale.start a k) := by
  have g := Duet.partialPass (Scale.unary k) (trailer a).ones
  rw [move] at g
  have h := (Drift.written 4 route a).run (recover k).1
  rw [(recover k).2] at h
  exact g.thenDo (Reach.full h)

def execute (a : Tape) := trailer (Stack.pop [] a)

theorem joined (a : Tape) (n : Nat) :
    Reach (finish (execute a) n) (Scale.start a n) :=
  (restored (Stack.pop [] a) (5*n+1)).thenDo (Reach.full (Stack.read [] a n true))

theorem reached (a : Tape) (x y : Nat) :
    let w := literal (execute a) x y
    ∃j,stamp w (15*y+11)≤j ∧ Fifo.read w j=Scale.start a (x+y) :=
  joined a (x+y) _ _ (binary ..)

theorem continues (a : Tape) (x y : Nat) :
    (∃i,line source (literal (execute a) x y) i=[]) ↔ drains (Scale.start a (x+y)) := by
  obtain ⟨j,_,e⟩ := reached a x y
  rw [Duet.rest _ j,e]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
