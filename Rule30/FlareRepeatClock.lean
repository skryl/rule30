import Rule30.CompassQueueFlareRetryPulse
import Rule30.CompassQueueFlareClosed
import Rule30.CompassQueueFlareColumnTime
import Rule30.CompassQueueBinaryPath

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Repeat
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)
set_option Elab.async false

def loop : CTS.Program where
  size := 1
  positive := by decide
  rules _ := [true]

def bits (b : Bool) : Nat := if b then 0x8ab8 else 0x9ab8
def board (b : Bool) := Rounds.install 0 (bits b)
def encode := Rounds.code 0 (fun w => bits (w.head?.getD false))

variable (b : Bool)

theorem installed : encode.row [b]=board b := Rounds.encoded ..

theorem ready : Armed (board b) (site 0) :=
  Rounds.armed 0 (by cases b <;> decide)

theorem top : Top (board b) (site 0) (bits b) := Rounds.initial 0 _

def clock := Rounds.clock 0 (bits b) 0 15 (age 0 [b])
  ((top b).returns (k:=15) (by cases b <;> decide))

theorem loaded : Binary.Loaded (clock b) loop := by
  change (List.ofFn fun i : Fin (Fast.raw loop).length =>
    board b (site 0+↑(15:Nat)+↑i.val))=Fast.raw loop
  cases b <;> decide +kernel

theorem launch : (clock b).tap 1=21 :=
  (clock b).locate ((top b).higher 12) 1
    (by rw [show (clock b).P=1 from rfl];cases b <;> decide)

theorem returnTap : (clock b).tap 2=20 :=
  (clock b).locate ((top b).higher 11) 2
    (by rw [show (clock b).P=1 from rfl];cases b <;> decide)

theorem physical (t : Nat) (i : Int) :
    (clock b).row t i=run (board b) t (i+↑t) := by
  change frame (board b) (1*t) i=_
  rw [Nat.one_mul];rfl

theorem firstPin : (clock b).row 0 ((clock b).tap 1)=(!b) := by
  rw [launch,physical]
  cases b <;> decide +kernel

theorem childPin : (clock true).row 9 ((clock true).tap 2)=true := by
  rw [returnTap,physical]
  exact ((top true).run 9 11).trans (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Repeat
