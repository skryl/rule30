import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialAddPlain

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Unsigned four-input arithmetic. Three independent bits make a sum
and carry. The carry participates in a second addition with a fresh
fourth bit. The second carry is produced by the next ordinary tick.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Adder.Chain
open Rule30.Grid.Revisit.Visit Quad.Pulse.Beat

def word (a b c d : Bool) :=
  0x40f2+256*a.toNat+512*b.toNat+8192*c.toNat+32768*d.toNat

def after (a b c d : Bool) :=
  Repeat.manyBits (Quad.Pulse.Beat.Toggle.strip 56) (word a b c d)

theorem pins (a b c d : Bool) (j : Nat) :
    (word a b c d).testBit j=
      if j=8 then a else if j=9 then b else if j=13 then c
      else if j=15 then d else (0x40f2 : Nat).testBit j := by
  by_cases h : j<16
  · have g : ∀x y u v : Bool,∀j : Fin 16,(word x y u v).testBit j=
        if j.val=8 then x else if j.val=9 then y else if j.val=13 then u
        else if j.val=15 then v else (0x40f2 : Nat).testBit j := by decide +kernel
    exact g a b c d ⟨j,h⟩
  have g : word a b c d<2^16 := by decide +revert +kernel
  have e : 2^16≤(2:Nat)^j := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le g e),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x40f2<2^16) e)]
  simp [show j≠8 by omega,show j≠9 by omega,show j≠13 by omega,show j≠15 by omega]

theorem lowCheck (a b c d : Bool) :
    let y := (after a b c d).testBit
    let q := carryBit a b c
    y 13=sum a b c ∧ y 14=q ∧ y 15=(d ^^ (a && b && c)) ∧ y 16=(d ^^ q) := by
  decide +revert +kernel

theorem mask (a b c d : Bool) :
    ((d ^^ (a && b && c)) || carryBit a b c)=(d || carryBit a b c) := by decide +revert

theorem hold (a b c d : Bool) :
    Repeat.manyBits (stack 256) (word a b c d) % 2^17=word a b c d := by
  decide +revert +kernel

end Adder.Chain

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
