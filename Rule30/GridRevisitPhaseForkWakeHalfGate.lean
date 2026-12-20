import Rule30.GridRevisitPhaseForkWakeHalfInput
import Rule30.LampStopOctaveWakeZeroEdit

/-!
An entire row for the two-digit wake gate. All six observed events
are physical cells of one unedited Rule 30 orbit. The selected number
and input bit can be independent. Divisibility by four is weaker than
a zero test on the complete unbounded delay.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Half
open HiddenFollow HiddenTile
open Pair (Bits)
open Ruler (frame)
open Relay (put)

def westGate (n : Nat) : Row := fun i =>
  if i<point n-5 then false
  else (LampStop.Octave.WakeZero.phase ((136-epoch n%136)%136)).testBit (i-(point n-5)).toNat

def computer (q w f : Bits) (n : Nat) := load (westGate n) q w f n
def trial (N : Nat) (b : Bool) := computer (request N) (payload N) (operands N b) 269

variable {q : Bits} {k : Nat}

theorem gate (q w f : Bits) (n : Nat) :
    Strip (computer q w f n) (point n-5) 5
      (LampStop.Octave.WakeZero.phase ((136-epoch n%136)%136)) := by
  intro i l
  rw [computer,west _ _ _ _ _ _ (by omega),westGate,if_neg (by omega),
    show (point n-5+↑i-(point n-5)).toNat=i by omega]

theorem left (q w f : Bits) (n : Nat) (i : Int) (l : i<point n-5) :
    computer q w f n i=false := by
  rw [computer,west _ _ _ _ _ _ (by omega),westGate,if_pos l]

theorem prepare (w f : Bits) (h : Delay.Latch.First q k) (n : Nat) :
    Strip (frame (computer q w f n) (epoch n)) (point n-5) 5 24 :=
  LampStop.Octave.WakeZero.prepare (gate q w f n) ((program _ w f h n).2)

theorem contact (w f : Bits) (h : Delay.Latch.First q k) (n : Nat) :
    let x := computer q w f n
    let c := count k w f n
    let b := data k w f n
    let j := point n
    let t := epoch n+time c
    Strip (frame x (epoch n+34*c)) (j+269) 33 0x1e92b8c32 ∧
    frame x (epoch n+34*c) (j+302)=b ∧
    frame x t (j+5)=parity c ∧
    frame x t (j+16)=(b && !parity c) ∧
    frame x t (j-4)=parity (c/2) ∧
    frame x (t+22) (j-5)=(b && decide (c%4=0)) := by
  dsimp only
  have z := prepare w f h n
  have a := (program (westGate n) w f h n).1
  have r := (active (westGate n) w f h n).raw
  have g := raw (westGate n) w f h n
  have v := LampStop.Octave.WakeZero.digit a z
  have u := LampStop.Octave.WakeZero.out a z
  rw [←Ruler.add] at v
  rw [←Ruler.add,←Nat.add_assoc] at u
  rw [show point n+269=source n-3261 by unfold point;omega,
    show point n+302=source n-3261+33 by unfold point;omega]
  exact ⟨r.1,r.2,g.1,g.2,v,u⟩

theorem causal (w f : Bits) (h : Delay.Latch.First q k) (n : Nat) (b : Bool) :
    let x := computer q w f n
    let c := count k w f n
    let j := point n
    let a := put (frame x (epoch n+34*c)) (j+302) b
    let v := put (frame x (epoch n+time c)) (j-4) b
    frame a (229-start (parity c)+22) (j-5)=(b && decide (c%4=0)) ∧
    frame v 22 (j-5)=(data k w f n && !parity c && !b) := by
  have z := prepare w f h n
  have e := (placed (westGate n) q w f n).ready (arrive _ w f h n)
  have r := LampStop.Octave.WakeZero.write ((program (westGate n) w f h n).1) z b
  rw [←Ruler.add] at r
  refine ⟨?_,r⟩
  rw [show point n-5=source n-3261-269-5 by unfold point;omega] at z
  have a := (LampStop.Octave.WakeZero.wake e.1 e.2.1 z b).2.2
  rw [←Ruler.add,show source n-3261+33=point n+302 by unfold point;omega,
    show source n-3261-269-5=point n-5 by unfold point;omega] at a
  exact a

theorem two_digits (N : Nat) (b : Bool) :
    let x := trial N b
    let j := point 269
    let t := epoch 269+time N
    Strip (frame x (epoch 269+34*N)) (j+269) 33 0x1e92b8c32 ∧
    frame x (epoch 269+34*N) (j+302)=b ∧
    frame x t (j+5)=parity N ∧
    frame x t (j+16)=(b && !parity N) ∧
    frame x t (j-4)=parity (N/2) ∧
    frame x (t+22) (j-5)=(b && decide (N%4=0)) := by
  have z := contact (payload N) (operands N b) (first N) 269
  dsimp only at z
  rw [(loaded N b).1,(loaded N b).2] at z
  exact z

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Half
