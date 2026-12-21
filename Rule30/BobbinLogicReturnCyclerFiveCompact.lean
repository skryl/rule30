import Rule30.BobbinLogicReturnCyclerFiveRun

/-!
One short terminal word restores exactly the original population
unit and cursor after division with gain two. The next population
is zero exactly when the third raw binary cell is high after one
more sweep. The terminal word changes.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Five.Compact
open Action (rep)
open Drift (Sends)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def initial : Tape := [3,3,1,2,0,3,4,2,2,3,1,3,3,1,1,3,3,1,2,3,3,4,0,2,0,3,3,4,2]
def final : Tape := [1,3,4,1,1,2,3,4,0,2,3,4,0,4,0,1,4,0,1,3,4,0,1,3,4,0,1,4,0,1,3,4,0,1,4,4]
def path : Tape := [4,3,0,4,3,1,1,1,1,4,4,1,0,4,4,1,0,4,3,3]

theorem doubles : Sends path (store 25) path (store 2) := by
  apply Reel.sound
  decide +kernel

theorem right : Sends path (unit++initial) (path.tail++[4]) final := by
  apply Reel.sound
  decide +kernel

theorem next (n : Nat) :
    turns (board initial (25*n+1)) 20=board final (2*n) := by
  have a : Sends path (store (25*n)) path (store (2*n)) := by
    rw [store,store,rep.mul,rep.mul]
    exact Scale.copies doubles n
  have b := a.join right
  have h := Scale.closes (a:=store (25*n)++(unit++initial)) (p:=4) (i:=path) (q:=4)
    (by rw [b.1];rfl)
  rw [b.2] at h
  rw [board,store,rep.back,List.append_assoc]
  exact h

def input (n : Nat) := tape initial (25*n+1)

theorem boundary (n : Nat) :
    Fifo.read (input n) (stamp (input n) 20)=board final (2*n) := by
  rw [Fifo.exact,input,tape,Energy.install]
  exact next n

theorem zero (n : Nat) :
    (line source (input n) (stamp (input n) 21))[2]?=some (decide (n=0)) := by
  rw [show 21=20+1 from rfl,stamp,produced,boundary]
  cases n <;> rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Five.Compact
