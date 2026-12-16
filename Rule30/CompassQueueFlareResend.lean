import Rule30.CompassQueueFlareRetryCommands
import Rule30.CompassQueueFlareRetryRun
import Rule30.CompassQueueFlarePortControl
import Rule30.CompassQueueFlareHeartbeat

/-! A single marked rule consumes a bit and copies a high. The two
initial rows differ only at the physical first tap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend

open Fast (Clock Top)
open Center.Reverse (word short)
open Center (word_bit)
open Rounds (waits due testFlip)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false

def program : CTS.Program where
  size := 1
  positive := by decide
  rules _ := [true]

def target : Plan.Target where
  prog := program
  mark := ⟨0,by decide⟩
  width := 2
  expands := by decide
  fits := fun _ => by exact Nat.le_succ 1

def fuel (b : Bool) := if b then 0x1de1c78 else 0x1ce1c78
def board (n : Nat) (b : Bool) := Rounds.install n (fuel b)
def code (n : Nat) := Rounds.code n (fun w => fuel (w.head?.getD false))

variable (n : Nat) (b : Bool)

theorem placed : (code n).row [b]=board n b := Rounds.encoded ..

theorem top : Top (board n b) (site n) (fuel b) := Rounds.initial n _

theorem ready : Armed (board n b) (site n) :=
  Rounds.armed n (by cases b <;> decide)

theorem returns : ∀ i≥site n+↑(23:Nat),frame (board n b) (2^1) i=board n b i :=
  (top n b).returns (k:=23) (by cases b <;> decide)

def clock := Rounds.clock n (fuel b) 1 23 (launch 0 [b]) (returns n b)

theorem loaded : (clock n b).Loaded program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (Ray.walk (fuel b) 1).testBit (24+i.val))=Fast.raw program := by
    cases b <;> decide +kernel
  apply Eq.trans _ h
  unfold Clock.table
  congr 1
  funext i
  rw [←(top n b).run 1 (24+i.val)]
  change frame (board n b) 1 (site n+↑(23:Nat)+1+↑i.val)=_
  exact congrArg (frame (board n b) 1)
    (show site n+↑(23:Nat)+1+↑i.val=site n+↑(24+i.val:Nat) by omega)

theorem initialTap : (clock n b).tap 1=site n+20 :=
  (clock n b).locate ((top n b).higher 20) 1 (by
    rw [show (clock n b).P=2 from rfl];cases b <;> decide)

theorem childTap : (clock n true).tap 4=site n+15 :=
  (clock n true).locate ((top n true).higher 15) 4 (by
    rw [show (clock n true).P=2 from rfl];decide +kernel)

theorem literal : board n b ((clock n b).tap 1)=b := by
  rw [initialTap,show site n+20=site n+↑(20:Nat) from rfl,top n b 20]
  cases b <;> decide

theorem toggle : Copy.flip (board n true) (site n+20)=board n false :=
  Retry.toggle n (j:=20) (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend
