import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDigitApplication

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Prewinding the table through both stages leaves AND and OR separated
by one bare site. Prove the literal layout with two bit-parallel facts
for each selector and gate.
-/

namespace Field.Crystal.Digit
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Gate.Pin
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane

def table (a : Bool) : Fn := if a then 1 else 7

def pre : Which → Bool → Nat
  | .low,true => 0x6303d
  | .low,false => 0xa303d
  | .high,true => 0xde768
  | .high,false => 0x1e768

def pin : Which → Bool → Nat
  | .low,true => 0x4303d
  | .low,false => 0x0303d
  | .high,true => 0x7e768
  | .high,false => 0x3e768

def pack (q : Which) (w : Nat) := raw q ||| (w <<< width q)

theorem checked (q : Which) (a : Bool) :
    Repeat.manyBits (lead q).reverse (pre q a) % 2^20=word (table a) ∧
    Repeat.manyBits (stack 20) (pack q (pin q a)) % 2^(width q+20)=pack q (pre q a) := by
  cases q <;> cases a <;> decide +kernel

theorem unpack {t : Trace} {u : Nat} (h : Repeat.manyBits t w % 2^l=u)
    (e : ∀j<l,x j=u.testBit j) : ∀j<l,Repeat.unscan t x j=w.testBit j := by
  have a : ∀j<l,x j=fillTrace t w.testBit j := by
    intro j hj
    simp only [e _ hj,Repeat.many_ok,←h,Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and]
  have r := Zero.Cycle.undo a t
  rwa [Repeat.unpacked] at r

theorem actual (q : Which) (b : Bool) (s : Tape) :
    ∀j<width q+20,reserve 20 (Digit.load q (Rec.concat (word (table b)).testBit 20 s)) j=
      (pack q (pin q b)).testBit j := by
  obtain ⟨u,v⟩ := checked q b
  have g : ∀j<20,Rec.concat (word (table b)).testBit 20 s j=(word (table b)).testBit j :=
    fun _ l => if_pos l
  apply unpack v
  intro j hj
  rw [Digit.load,plate,Rec.concat,pack,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases h : j<width q
  · simp [h,show ¬width q≤j by omega]
  have a : raw q<2^(width q) := by cases q <;> decide +kernel
  have f := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))
  rw [if_neg h,unpack u g _ (by omega),f]
  simp [Nat.le_of_not_lt h]

end Gate.Pin

end Field.Crystal.Digit

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
