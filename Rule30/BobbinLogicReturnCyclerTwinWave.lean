import Rule30.BobbinLogicReturnCyclerTwinReport
import Rule30.BobbinLogicReturnCyclerTwinAnchor

/-! A literal seven-sweep return on the five-rule source.
An arbitrary number of copies of a 42-label block can be inserted
at the cut. Groups of 25 preserve the terminal history too. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

def control : Tape := [3,3,4,2,3,4,2,1,3,3,4,1,3,4,3,4,2,4,2,0,1,4]
def tail : Tape := [0,1,3,1,2,1,0,1]
def loop : Tape := [0,1,3,1,2,1,0,1,0,3,4,2,4,0,3,4,1,2,1,2,3,3,4,2,3,4,2,1,3,3,4,1,3,4,3,4,2,4,2,0,1,4]
def low : Tape := [4,2,1,2,3,2,0]
def rest : Tape := [1,4,4,2,1,1,3]
def high : Tape := [4,0,2,0,3,2,0]
def testAt : Tape := [1,2,2,3,3,4,4]
def answer : Tape := [1,0,2,0,2,1,3,4,1,2,1,2,1,0,1,0,1,2,4,4,1,0,1,2,1]

def prefixWord : Tape := [2]++control
def unit := rep loop 25
def bank (n : Nat) := rep unit n
def pulse : Tape := [3,3,3]
def count (n : Nat) := rep pulse n

theorem enters : Sends low prefixWord rest prefixWord := by
  apply Reel.sound
  decide +kernel

theorem leaves : Sends rest tail (low.tail++[4]) tail := by
  apply Reel.sound
  decide +kernel

theorem one : Sends rest loop rest loop := by
  apply Reel.sound
  decide +kernel

theorem terminal : Sends high prefixWord testAt answer := by
  apply Reel.sound
  decide +kernel

theorem shift : act (pulse++tail) testAt=high.tail++[0] := by
  rw [←Front.observes.iff]
  decide +kernel

theorem stable : act unit testAt=testAt := by
  rw [←Front.observes.iff]
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave
