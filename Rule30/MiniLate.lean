import Rule30.MiniLateData

namespace Rule30.Diagonal.Packets.Mini.Contact
open Ground (right)
open Packet Plan.Packed

theorem ready (x h : Bool) : Has (pair x h) (-25736) 36011 (packed x h) := by
  have b := after block 9 (m:=36011) (by decide)
  have e : right base 9 (-16) = true := by
    have v : (evolve segment 9).testBit 25720 = right base 9 (-16) :=
      b 25720 (by decide)
    exact v.symm.trans (by decide +kernel)
  have f : right base 9 (-25696)=false := (first 9 (by decide)).1
  intro i hi
  rw [packed,Nat.testBit_xor,Nat.testBit_xor,b i hi,pair,single,Forward.put,Forward.put]
  by_cases z : i=40
  · subst i
    rw [show (-25736:Int)+↑(40:Nat)= -25696 by decide,f,if_pos rfl]
    cases x <;> cases h <;> decide +kernel
  by_cases z' : i=25720
  · subst i
    rw [show (-25736:Int)+↑(25720:Nat)= -16 by decide,e,if_neg (by decide : (-16:Int)≠ -25696),if_pos rfl]
    cases x <;> cases h <;> decide +kernel
  rw [if_neg (show (-25736:Int)+i≠ -25696 by omega),if_neg (show (-25736:Int)+i≠ -16 by omega)]
  have bit (k : Nat) (le : i≠k) (b : Bool) :
      (if b then 0 else (2^k:Nat)).testBit i = false := by
    cases b <;> simp [Nat.testBit_two_pow,le,Ne.symm le]
  rw [bit 25720 z',bit 40 z,Bool.xor_false,Bool.xor_false]

theorem before_gate (x h : Bool) :
    Has (right (pair x h) 17968) (-25736) 75 (beforeWindow x h) := by
  apply (after (ready x h) 17968 (m:=75) (by decide)).replace (Nat.le_refl _)
  cases x <;> cases h
  · exact zero_zero
  · exact zero_one
  · exact one_zero
  · exact one_one

theorem at_gate (x h : Bool) :
    Has (right (pair x h) 17969) (-25736) 73 (window x h) := by
  have e := after (before_gate x h) 1 (m:=73) (by decide)
  rw [← Ground.add] at e
  exact e

end Rule30.Diagonal.Packets.Mini.Contact
