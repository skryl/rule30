import Rule30.CompassQueueFlareResendThird

/-! The one-rule repeater can drive a receiver with two early misses. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Example

open Fast (Clock Top)
open Center.Reverse (word short)
open Center (word_bit)
open Rounds (waits due testFlip)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false

open Retry.Anchor.Duet (Site located)

def fuel (b : Bool) := if b then 0x75cc878 else 0x71cc878
def board (n : Nat) (b : Bool) := Rounds.install n (fuel b)

variable (n : Nat) (b : Bool)

theorem top : Top (board n b) (site n) (fuel b) := Rounds.initial n _

theorem ready : Armed (board n b) (site n) :=
  Rounds.armed n (by cases b <;> decide)

theorem rest : Port.Rest (board n b) (site n) :=
  ⟨(ready n b).1,(Rounds.packed (top n b) _).trans (by cases b <;> decide)⟩

def clock := Rounds.clock n (fuel b) 1 25 (launch 0 [b])
  ((top n b).returns (k:=25) (by cases b <;> decide))

theorem loaded : (clock n b).Loaded program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (Ray.walk (fuel b) 1).testBit (26+i.val))=Fast.raw program := by
    cases b <;> decide +kernel
  apply Eq.trans _ h
  unfold Clock.table
  congr 1
  funext i
  rw [←(top n b).run 1 (26+i.val)]
  change frame (board n b) 1 (site n+↑(25:Nat)+1+↑i.val)=_
  exact congrArg (frame (board n b) 1)
    (show site n+↑(25:Nat)+1+↑i.val=site n+↑(26+i.val:Nat) by omega)

theorem initialTap : (clock n b).tap 1=site n+22 :=
  (clock n b).locate ((top n b).higher 22) 1 (by
    rw [show (clock n b).P=2 from rfl];cases b <;> decide)

theorem literal : board n b ((clock n b).tap 1)=b := by
  rw [initialTap,show site n+22=site n+↑(22:Nat) from rfl,top n b 22]
  cases b <;> decide

theorem toggle : Copy.flip (board n true) (site n+22)=board n false :=
  Retry.toggle n (j:=22) (by decide)

theorem report (i : Nat) : (clock n b).RawReport [1] 0 i 0 ↔ b=true :=
  ((clock n b).rawMarkedStep (p:=target) (loaded n b)
    ((clock n b).start (w:=[b]) rfl) i).symm.trans (marks b i)

theorem child : Site (clock n true) 49 3 98 (site n+111) := by
  have v : (clock n true).tap 4=site n+13 :=
    (clock n true).locate ((top n true).higher 13) 4 (by
      rw [show (clock n true).P=2 from rfl];decide +kernel)
  refine located (q:=clock n true) (w:=[]) rfl rfl ?_
  rw [show 3+1=4 from rfl,v];omega

theorem copy : run (board n b) 98 (site n+111)=b := by
  have e := (top n b).run 98 13
  rw [frame,show site n+↑(13:Nat)+↑(98:Nat)=site n+111 by omega] at e
  rw [e]
  cases b <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Example
