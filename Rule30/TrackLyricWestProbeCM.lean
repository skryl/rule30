import Rule30.TrackLyricWestProbeRun

/-! Both complete eight-phase compilations at the same absolute pair.
The correction table is used during startup only. The amount needed
is bounded using the size of the input patch, for an arbitrarily long
subsequent computation. -/
namespace Rule30.TrackLyric.West.Probe
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1400

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    reports Fixed.source (Fixed.encoding.row w) ↔ Two.CM.Terminates p s :=
  (universal Fixed.P _
    (Clock.firstBit (Weave.Counter.Small.symbols Universal.size)
      (Weave.Counter.Small.machine Universal.program)
      (Weave.Counter.Small.input
        (Fixed.start (Universal.number (Two.CM.program p) (Two.CM.start p s)))))).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twin (p : Two.CM.Table) (s : Two.CM.State) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    reports Twin.Fixed.program x ↔ Two.CM.Terminates p s :=
  (universal Twin.Fixed.P _
    (Clock.firstBit (Twin.symbols Universal.size) (Twin.controller Universal.program)
      (Twin.compact (Universal.initial (Two.CM.program p) (Two.CM.start p s))))).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem patch (p : CTS.Program) (w : Word) :
    period p*8^w.length<2*Queue.stamp p w := by
  have g := West.range 0 w
  rw [Nat.zero_add,scale,Nat.pow_zero,Nat.one_mul] at g
  have a := Nat.mul_lt_mul_of_pos_left g (positive p)
  rw [Nat.mul_left_comm] at a
  rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,←period]
  omega

theorem surveyBound (p : CTS.Program) (w : Word) :
    Station.deadline p w.length<12*extent p w := by
  rw [Station.deadline,Nat.mul_assoc,extent]
  exact Nat.mul_lt_mul_of_pos_left (patch p w) (by decide)

theorem liveBound (p : CTS.Program) (w : Word) :
    Clock.boot p w.length<39268272549*extent p w := by
  have b := patch p w
  have z := Nat.le_mul_of_pos_right (period p) (Nat.pow_pos (n:=w.length) (by decide : 0<8))
  rw [Clock.boot,Nat.mul_add (period p) 1,Nat.mul_one,←Nat.mul_assoc (period p),extent]
  omega

end Rule30.TrackLyric.West.Probe
