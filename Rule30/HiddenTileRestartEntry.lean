import Rule30.HiddenTileRestartStep

/-!
A fixed quiet prelude for a two-bit record with any threshold.
The leading zero is a dummy data block. All 3,771 detector
windows are independent of the two symbols that follow.
-/
namespace Rule30.HiddenTile.Restart
open Difference (board gate)
open Balance (launch block)

def cap (x : Row) : Row := fun i =>
  if i<3744 then x i else (0x2100:Nat).testBit (i-3744).toNat

set_option exponentiation.threshold 16384 in
set_option maxHeartbeats 9000000 in
theorem payload :
    finalWord=2^3521*(2^234*0x2100+initial false)+(block false >>> 4759)%2^3521 := by
  decide +kernel

variable {x : Row} {k : Nat} {a b : Bool}

set_option exponentiation.threshold 16384 in
theorem entry (h : ∀ i, -11≤i → i<3744 → x i=board k [false,a,b] i) :
    Safe (cap x) 3771 := by
  refine ⟨finalWord,first,?_,runs⟩
  have e : launch k [false,a,b].length=3510 := by
    unfold launch Balance.port Balance.time
    simp only [List.length_cons,List.length_nil];omega
  have p := Difference.packet k [] [a,b] false
  rw [Difference.encoded,List.nil_append,Balance.position,e] at p
  change Strip (board k [false,a,b]) (-4770) 8280 (block false) at p
  have s := (Difference.upper k [false,a,b]).2
  rw [e] at s
  intro i hi
  rw [payload,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.pow_pos (by decide))),cap]
  split
  · rename_i l
    rw [h _ (by omega) l]
    split
    · rename_i f
      rw [Nat.testBit_mod_two_pow,decide_eq_true f,Bool.true_and,Nat.testBit_shiftRight,
        show (-11:Int)+↑i= -4770+↑(4759+i) by omega]
      exact p _ (by omega)
    rw [Nat.testBit_two_pow_mul_add _ (show initial false<2^234 by decide),
      if_pos (by omega),show (-11:Int)+↑i=3510+↑(i-3521) by omega]
    exact s _ (by omega)
  rw [if_neg (by omega),Nat.testBit_two_pow_mul_add _ (show initial false<2^234 by decide),
    if_neg (by omega),show (-11+↑i-3744:Int).toNat=i-3521-234 by omega]

end Rule30.HiddenTile.Restart
