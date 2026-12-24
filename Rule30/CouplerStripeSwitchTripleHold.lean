import Rule30.CouplerStripeSwitchTripleReturn

/-! The earlier two-bit message itself is already on a permanent
14-tick cycle. The upper rails may still be changing at this time. -/
namespace Rule30.WriteChain.Switch.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 2500000
open Carrier (ray)
open Clock (Returns)

theorem equality (m : Input) : (frame m 131)%2^141=(frame m 117)%2^141 := by
  cases m
  decide +revert +kernel

theorem short (m : Input) : Returns (field m) 280 117 14 := by
  intro i l
  by_cases p : i≤139
  · exact remote m _ _ (by decide) i p
  let j := (i-140).toNat
  have a := congrArg (fun n : Nat => n.testBit j) (equality m)
  dsimp only at a
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
    decide_eq_true (show j<141 by unfold j;omega),Bool.true_and,Bool.true_and,
    ←actual,←actual,show (140:Int)+↑j=i by unfold j;omega] at a
  exact a

theorem message (m : Input) (n : Nat) :
    ray (field m) (117+14*n) 279=(A m || B m) ∧
    ray (field m) (117+14*n) 280=(A m || ((!B m) && C m)) := by
  have v := (short m).times n
  rw [v 279 (by decide),v 280 (by decide)]
  exact ⟨(seen m).four,(seen m).five⟩

end Rule30.WriteChain.Switch.Triple
