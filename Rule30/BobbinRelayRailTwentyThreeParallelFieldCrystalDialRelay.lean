import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialIsolateMark

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A second full adder accepts a generated M-register plus two fresh raw
cells. A 51-ray window suffices. After tick 10, its westernmost cell
and history for another 25 ticks cannot see any later eastern inputs.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace RelayAdder
open Adder Pair.BoundaryPulse

def bits (a b : Bool) := 0x4da7a0ac52cac ||| (a.toNat <<< 1) ||| (b.toNat <<< 6)
def init (c : Bool) := ((register c).take 10).reverse
def before := digits "2020212022"
def after := digits "0222221020202022121202221"
def first (a b c : Bool) := Repeat.manyBits (init c) (bits a b)
def second (a b c z : Bool) := Repeat.manyBits (List.replicate 25 cold)
    (Isolate.edit z (first a b c))

def load (a b : Bool) (s : Tape) :=
  Rec.concat (bits a b).testBit 51 (Repeat.unscan before (Repeat.unscan after s))
def plate (a b : Bool) (s : Tape) := load a b (Raw.load s)

theorem pins (a b : Bool) (j : Nat) :
    (bits a b).testBit j=if j=1 then a else if j=6 then b else (0x4da7a0ac52cac : Nat).testBit j := by
  by_cases h : j<7
  · have q : ∀x y : Bool,∀j : Fin 7,
        (bits x y).testBit j=if j.val=1 then x else if j.val=6 then y else
          (0x4da7a0ac52cac : Nat).testBit j := by decide +kernel
    exact q a b ⟨j,h⟩
  have e (x : Bool) (l : Nat) (g : l≤6) : (x.toNat <<< l).testBit j=false := by
    have q : x.toNat <<< l<2^7 := by
      rw [Nat.shiftLeft_eq]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by cases x <;> decide : x.toNat≤1))
        (by rw [Nat.one_mul];exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) g) (by decide))
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le q (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [bits,Nat.testBit_or,Nat.testBit_or,e _ _ (by decide),e _ _ (by decide)]
  simp [show j≠1 by omega,show j≠6 by omega]

theorem certify (a b c : Bool) :
    walk (init c) (first a b c).testBit 51=before ∧
    (first a b c).testBit 6=sum a b c ∧
    (first a b c).testBit 8=carryBit a b c := by
  decide +revert +kernel

theorem receiver (a b c z : Bool) :
    walk (List.replicate 25 cold) (second a b c z).testBit 51=after ∧
    (second a b c z).testBit 50=(!z) := by
  decide +revert +kernel

theorem line (h : Window x n w s) (u : j<w) (v : 2*t≤j) :
    steps x t (n+j)=steps s t j := by
  induction t generalizing j with
  | zero => exact h j u
  | succ t ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤j by omega)
    rw [Nat.add_comm 2 m,←Nat.add_assoc n,steps,steps,push,push]
    rw [Nat.add_assoc n m 2,Nat.add_assoc n m 1,ih (by omega) (by omega),
      ih (by omega) (by omega),ih (by omega) (by omega)]

theorem historyEq (h : Window x n (w+2) s) (d : 2*t≤w+2) :
    trace (steps x t) (n+(w+2)) t=trace (steps s t) (w+2) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trace,trace,steps,steps,RingScan.recover,RingScan.recover,ih (by omega),
      ←Nat.add_assoc n,Growth.decode,Growth.decode,Nat.add_assoc n w 1,
      line h (by omega) (by omega),line h (by omega) (by omega)]

end RelayAdder

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
