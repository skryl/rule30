import Rule30.TransitSweepLimit
import Rule30.TransitSweepData

/-!
The first two gates of an explicit finite seed, starting with no
settling delay. The certificate compares three rows per level.
The preceding general proof applies indefinitely after these gates.
-/
namespace Rule30.Transit.Sweep.Example
open Carrier (ray)
open Wake (tap Rail book)

def source : Row := fun j => if 0≤j then input.testBit j.toNat else false

def packed : Nat → Nat
  | 0 => input
  | t+1 =>
    let x := packed t
    (x <<< 2) ^^^ ((x <<< 1) ||| x)

set_option exponentiation.threshold 90000
set_option maxRecDepth 3000
set_option maxHeartbeats 1500000

theorem edge : Center.Edge source 0 :=
  ⟨by decide +kernel,fun _ l => if_neg (by omega)⟩

theorem blank (j : Int) (hi : 87867<j) : source j=false := by
  have sm : input<2^87868 := by decide +kernel
  rw [source,if_pos (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le sm (Nat.pow_le_pow_right (by decide) (by omega)))

theorem bit (t j : Nat) : (packed t).testBit j=ray source t j := by
  induction t generalizing j with
  | zero => simp [packed,Wake.start,source]
  | succ t ih =>
    have prev (d : Nat) : ((packed t) <<< d).testBit j=ray source t ((j : Int)-d) := by
      rw [Nat.testBit_shiftLeft]
      by_cases h : d≤j
      · simpa [h,Int.ofNat_sub h] using ih (j-d)
      simp [h,(Wake.edge edge t).2 _ (show (j : Int)-d<0 by omega)]
    rw [Carrier.advance,localRule,← ih,packed,Nat.testBit_xor,Nat.testBit_or,prev,prev]
    rfl

def test (i j : Nat) :=
  ((packed 0 ^^^ packed (2^i)) &&& (2^j-1))=0 ∧
    (packed (2^i+2^i)).testBit j≠(packed (2^i)).testBit j

instance (i j : Nat) : Decidable (test i j) := by unfold test;infer_instance

def Certified (i j : Nat) :=
  tap source 0 i=j ∧ Rail source (2^i) j

theorem certify {i j : Nat} (h : test i j) : Certified i j := by
  have f : Wake.Closed (ray source 0) (2^i) (↑j-1) := by
    intro k l
    rw [Wake.start]
    by_cases neg : k<0
    · rw [(Wake.edge edge _).2 _ neg,edge.2 _ neg]
    have a := congrArg (fun r => Nat.testBit r k.toNat) h.1
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      decide_eq_true (show k.toNat<j by omega),Bool.and_true,Nat.zero_testBit,bit,
      Int.toNat_of_nonneg (by omega : 0≤k),Wake.start] at a
    exact (show ∀ a b : Bool, (a ^^ b)=false → b=a by decide) _ _ a
  have g := h.2
  rw [bit,bit] at g
  have u := Wake.certificate edge f (by rw [Nat.zero_add];exact g)
  rw [Wake.start] at u
  exact ⟨u.1.symm,u.2⟩

theorem cells :
    Certified 0 3 ∧ Certified 1 8 ∧ Certified 2 29 ∧ Certified 3 400 ∧
      Certified 4 87867 :=
  ⟨certify (by decide +kernel),certify (by decide +kernel),certify (by decide +kernel),
    certify (by decide +kernel),certify (by decide +kernel)⟩

end Rule30.Transit.Sweep.Example
