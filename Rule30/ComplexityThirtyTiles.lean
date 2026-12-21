import Rule30.ComplexityThirtyData

/-! Verify the packed description of a long concatenation without
enumerating its individual sites. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 65536

namespace Thirty
open Horizon

def raw : List Tile → Nat
  | [] => 0
  | a :: u => bits a ||| (raw u <<< rays a)

theorem pack (u : List Tile) (s : Tape) (i : Nat) (h : i<span u) :
    tape u s i=(raw u).testBit i := by
  induction u generalizing i with
  | nil => simp [span] at h
  | cons a u ih =>
    rw [span] at h
    rw [tape,place,Rec.concat,raw,Nat.testBit_or,Nat.testBit_shiftLeft]
    split
    next h =>
      simp [Nat.not_le_of_lt h]
    next h =>
      have g : rays a≤i := by omega
      have m : bits a<2^rays a := (show ∀b : Tile,bits b<2^rays b by decide +kernel) a
      have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le m (Nat.pow_le_pow_right (by decide) g))
      simp only [z,g,decide_true,Bool.true_and,Bool.false_or]
      apply ih
      omega

theorem shape : span stretch=18230 ∧ raw stretch=stretched := by decide +kernel

end Thirty
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
