import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialAddOutput

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A constant 52-ray plate isolates a generated full-adder carry. The
first 64 ticks seen by later material agree across all eight inputs,
even after an arbitrary one-cell replacement of the carry at tick 24.
The very next input to the receiver is the complement of that carry.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Isolate
open Rule30.Grid.Revisit.Visit Adder

def bits (a b c : Bool) := (0xfe25715563cc3 <<< 9) ||| Plain.start a b c

def before := digits "121212121021222102020002"
def after := digits "2121212102210221202020212002212121210212"

def first (a b c : Bool) := Repeat.manyBits (stack 2) (bits a b c)
def edit (z : Bool) (w : Nat) := ((w &&& 255) ||| (z.toNat <<< 8)) ||| ((w >>> 9) <<< 9)
def second (a b c z : Bool) :=
  Repeat.manyBits (Quad.Pulse.Beat.Toggle.strip 40) (edit z (first a b c))

theorem pins (a b c : Bool) (j : Nat) :
    (bits a b c).testBit j=if j=0 then a else if j=2 then b else if j=5 then c
      else (0xfe25715563cc3 <<< 9 : Nat).testBit j := by
  rw [bits,Nat.testBit_or,Plain.input]
  by_cases u : j=0
  · subst j;decide +revert +kernel
  by_cases v : j=2
  · subst j;decide +revert +kernel
  by_cases w : j=5
  · subst j;decide +revert +kernel
  simp [u,v,w]

theorem source (a b c : Bool) :
    walk (stack 2) (first a b c).testBit 61=before ∧
      (first a b c).testBit 8=carryBit a b c := by
  decide +revert +kernel

theorem fan (a b c z : Bool) :
    walk (Quad.Pulse.Beat.Toggle.strip 40) (second a b c z).testBit 61=after ∧
      (second a b c z).testBit 60=(!z) := by
  decide +revert +kernel

theorem edited (z : Bool) (w j : Nat) :
    (edit z w).testBit j=if j=8 then z else w.testBit j := by
  rw [edit,Nat.testBit_or,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases h : j<9
  · have c : ∀i : Fin 9, (255 : Nat).testBit i=decide (i.val<8) := by decide +kernel
    have g := c ⟨j,h⟩
    dsimp only at g
    by_cases u : j=8
    · subst j;cases z <;> simp [g]
    simp [g,show j<8 by omega,show ¬8≤j by omega,show ¬9≤j by omega,u]
  have e := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 255<2^8)
    (Nat.pow_le_pow_right (by decide) (show 8≤j by omega)))
  have d := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases z <;> decide : z.toNat<2^1)
    (Nat.pow_le_pow_right (by decide) (show 1≤j-8 by omega)))
  simp [d,e,show 9≤j by omega,Nat.testBit_shiftRight,show 9+(j-9)=j by omega,show j-9+9=j by omega,
    show j≠8 by omega]

end Isolate

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
