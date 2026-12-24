import Rule30.BobbinLogicReturnCyclerTwinProduct
import Rule30.BobbinLogicTailTrioBranch

/-! One fixed multiplier script behind the live quotient. Its two
bracketing timer words select an arbitrary positive multiplier.
The output is a full Trio register ready for another low-digit test. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product.Tail
open Action (act below rep)
open Drift (Sends Wait flat)
open Reel (ticks)
open Calls.Tail
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

/-- The last controller hands the first phase of collapse to the next sweep. -/
def endDelay (k : Nat) := Drift.deposit (clock k) [3,3,0,0,0,0,3]
def control (k : Nat) (w : Tape) := left k ++ slot w ++ endDelay k

theorem wake (k : Nat) (w : Tape) :
    Sends (flat (15*k+9)) (control k w) (flat (15*k+8)++[3]) w := by
  have l : Wait (clock k) (left k) (Drift.shifts 2) := Drift.deposit_ok _ _
  have r : Wait (clock k) (endDelay k) [3,3,0,0,0,0,3] := Drift.deposit_ok _ _
  have m := Drift.encode_ok (clock k) 4 w
  rw [stored] at m
  have a := l.thenRun (show Sends [4,4] (Drift.shifts 2) [1,4] [] from ⟨rfl,rfl⟩)
  have b := r.thenRun (show Sends [1,4] [3,3,0,0,0,0,3] [4,3] [] from ⟨rfl,rfl⟩)
  have z := (a.join m).join b
  rw [List.nil_append,List.append_nil] at z
  rw [show 15*k+9=clock k+2 from rfl,show 15*k+8=clock k+1 from rfl,
    Drift.flat.add,Drift.flat.add,List.append_assoc]
  exact z

def agedTail (k y z : Nat) :=
  rep (ticks 1 (5*k+3) ++ [4]) y ++ ticks 1 (5*z)

theorem bank (k y z : Nat) :
    Wait (15*k+9) (Scale.unary y ++ ticks 1 (5*z)) (agedTail k y z) := by
  rw [Wait,show 15*k+9=3*(5*k+3) by omega,←ageFlat]
  exact Sends.join (Scale.copies (Merge.grow _) _) (Reel.copies (Merge.hold _) _)

def start (k y z : Nat) (w : Tape) : State :=
  ⟨4,Scale.unary y ++ (ticks 1 (5*z) ++ control k w)⟩

theorem release (k y z : Nat) (w : Tape) :
    turns (start k y z w) (15*k+9)=⟨3,agedTail k y z ++ w⟩ := by
  have zc := Sends.join (bank k y z) (wake k w)
  let u := Scale.unary y ++ ticks 1 (5*z) ++ control k w
  have e : (4:Digit)::act u (flat (15*k+9))=flat (15*k+9)++[3] := by
    exact congrArg (List.cons (4:Digit)) zc.1
  have g := Scale.closes e
  rw [show below u _=agedTail k y z ++ w from zc.2,
    show (flat (15*k+9)).length=15*k+9 from List.length_replicate] at g
  rw [start,←List.append_assoc]
  exact g

def divide := (Scale.route .pop).dropLast ++ [2]
def path := Merge.collapse ++ [3,4] ++ divide ++ Trio.grow

theorem small : Sends divide (Scale.unary 5) divide [2] := by
  apply Reel.sound
  decide +kernel

theorem divideAll (n : Nat) :
    Sends (divide ++ Trio.grow) (Scale.unary (5*n)) (divide ++ Trio.grow) (rep Trio.unit n) := by
  rw [Scale.unary,Action.rep.mul]
  exact Scale.copies (small.thenRun Trio.transfer) n

theorem collected (k y z : Nat) :
    Sends Merge.collapse (agedTail k y z) Merge.collapse (ticks 1 (5*value k y z)) := by
  rw [value,Nat.mul_add,←Nat.mul_assoc,Reel.ticks_add]
  have t := Scale.copies (chunk k) y
  rw [show rep (ticks 1 (5*(k+1))) y=ticks 1 (5*(k+1)*y) from (Action.rep.mul ..).symm] at t
  exact Sends.join t (Reel.copies Merge.one _)

theorem readback (k y z : Nat) :
    Sends path (agedTail k y z) path (rep Trio.unit (value k y z)) := by
  have u : Sends [3,4] [1] [3,4] [4] := ⟨rfl,rfl⟩
  rw [path,List.append_assoc _ divide]
  exact ((collected k y z).thenRun (Reel.copies u _)).thenRun (divideAll _)

def script (v : Tape) := Drift.convert path (path.tail ++ [0]) v
def controller (k z : Nat) (v : Tape) := ticks 1 (5*z) ++ control k (script v)
def board (u : Tape) (y : Nat) : State := ⟨4,Scale.unary y ++ u⟩
def time (k : Nat) := 15*k + 129

theorem operate (k y z : Nat) (v : Tape) :
    turns (board (controller k z v) y) (time k)=Trio.board v (value k y z) := by
  have a := (readback k y z).join (Drift.realizes path (path.tail ++ [0]) v rfl)
  let u := agedTail k y z ++ script v
  have e : (3:Digit)::act u path=path++[0] := by
    rw [show act u path=path.tail++[0] from a.1]
    rfl
  have h := Scale.closes e
  rw [show below u path=rep Trio.unit (value k y z) ++ v from a.2] at h
  rw [show time k=15*k+9+path.length from rfl,turns.add]
  change turns (turns (start k y z (script v)) (15*k+9)) _=_
  rw [release]
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product.Tail
