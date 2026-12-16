import Rule30.BobbinLacePortLatch

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
open HiddenTile.Ivy.Fifo (Word line)
open Watched (alarm)
open Watched.Control Watched.Control.Motion
open Duet (Map first second compute select)
open Duet.Sync (ticks pad machine)
open Twelve.Guard (deadline)
set_option maxRecDepth 5200
set_option maxHeartbeats 1300000
set_option Elab.async false

/-! Stationary 01. No consultation of the queue reader at runtime.
An unrestricted finite payload can follow the two starting bits. -/
def board (u : Pairs) (z : Nat) := machine (full u) 0 z []
def heardAt (k : Nat) := deadline (ticks (k+1))+1

variable (u : Pairs) (z : Nat)

theorem station :
    if accept (compute (script u) 0) then First (board u z) (heardAt (last u))
    else ¬alarm.eventually (board u z) := by
  have g := Duet.Sync.report (full u) 0 z []
  rw [total,full,Duet.read] at g
  cases e : accept (compute (script u) 0) <;> rw [e] at g <;> exact g

theorem active (h : same u) : First (board u z) (heardAt (last u)) := by
  have g := station u z
  rwa [if_pos ((verdict u).mpr h)] at g

theorem quiet (h : ¬same u) : ¬alarm.eventually (board u z) := by
  have g := station u z
  rwa [if_neg (fun e => h ((verdict u).mp e))] at g

theorem result :
    alarm.eventually (board u z) ↔ ∃ t,line source (start u) t=[] := by
  rw [equality]
  constructor
  · intro h
    by_cases e : same u
    · exact e
    exact (quiet u z e h).elim
  intro h
  exact ⟨_,(active u z h).1⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
