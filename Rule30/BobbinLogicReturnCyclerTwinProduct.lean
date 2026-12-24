import Rule30.BobbinLogicReturnCyclerTwinProductClock

/-! Independent operands for positive multiplication followed by addition.
The result is an ordinary Scale register with an arbitrary continuation.
Only the pair of outer delay words depends on the first operand. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product
open Action (act below rep)
open Drift (Sends)
open Reel (ticks)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

def value (k y z : Nat) := (k+1)*y+z
def pulse := Merge.collapse ++ [3,4] ++ Scale.route .pop

theorem chunk (k : Nat) :
    Sends Merge.collapse (ticks 1 (5*k+3) ++ [4]) Merge.collapse (ticks 1 (5*(k+1))) := by
  rw [show 5*(k+1)=5*k+3+2 by omega,Reel.ticks_add 1 (5*k+3) 2]
  exact (Reel.copies Merge.one _).join Merge.two

theorem collected (k y z : Nat) :
    Sends Merge.collapse (aged k y z) Merge.collapse (ticks 1 (5*value k y z)) := by
  rw [value,Nat.add_comm ((k+1)*y),Nat.mul_add,←Nat.mul_assoc,Reel.ticks_add]
  have t := Scale.copies (chunk k) y
  rw [show rep (ticks 1 (5*(k+1))) y=ticks 1 (5*(k+1)*y) from (Action.rep.mul ..).symm] at t
  exact (Reel.copies Merge.one _).join t

theorem readback (k y z : Nat) :
    Sends pulse (aged k y z) pulse (Scale.unary (value k y z)) := by
  have u : Sends [3,4] [1] [3,4] [4] := ⟨rfl,rfl⟩
  have v : Sends (Scale.route .pop) (Scale.unary (5*value k y z))
      (Scale.route .pop) (Scale.unary (value k y z)) := by
    have h := Scale.many .pop (value k y z)
    rw [show Scale.factor .pop=1 from rfl,Nat.one_mul] at h
    exact h
  exact ((collected k y z).thenRun (Reel.copies u _)).thenRun v

def prepared (v : Tape) := Drift.convert (Scale.arrival 4 pulse) pulse v
def script (v : Tape) := slot (prepared v)
def controller (k z : Nat) (v : Tape) :=
  left k ++ script v ++ right k ++ ticks 1 (5*z)

def time (k : Nat) := 15*k+111

theorem operate (k y z : Nat) (v : Tape) :
    turns (Scale.start (controller k z v) y) (time k) = Scale.start v (value k y z) := by
  have h := Drift.realizes (Scale.arrival 4 pulse) pulse v rfl
  have f : Scale.Front 4 (prepared v) pulse v := ⟨h.1,h.2⟩
  have a := readback k y z
  have r := f.run a.1
  rw [a.2,show Scale.exit 4 pulse=4 from rfl] at r
  have t : time k=15*k+9+pulse.length := by
    rw [time,show pulse.length=102 from rfl]
  rw [t,turns.add]
  change turns (turns (start (prepared v) k y z) (15*k+9)) pulse.length=_
  rw [release]
  exact r

def literal (k y z : Nat) (v : Tape) : Word :=
  Energy.literal 4 (controller k z v ++ Scale.unary y)

theorem loaded (k y z : Nat) (v : Tape) :
    scan 0 (literal k y z v)=Scale.start (controller k z v) y :=
  Energy.install _ _

theorem binary (k y z : Nat) (v : Tape) (n : Nat) :
    let w := literal k y z v
    read w (stamp w (time k+n))=turns (Scale.start v (value k y z)) n := by
  dsimp only
  rw [Fifo.exact,loaded,turns.add,operate]

theorem raw (k y z : Nat) (v : Tape) (n : Nat) :
    let w := literal k y z v
    line source w (stamp w (time k+n+1))=children (turns (Scale.start v (value k y z)) n).ones := by
  dsimp only
  rw [stamp,produced,binary]

theorem drainsIff (k y z : Nat) (v : Tape) :
    (∃t,line source (literal k y z v) t=[]) ↔ drains (Scale.start v (value k y z)) := by
  rw [Fifo.halt,loaded,Depth.drop _ (time k),operate]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product
