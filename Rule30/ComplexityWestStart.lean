import Rule30.ComplexityWestSeed

/-!
The finite computation applies to the actual infinite row. Its eastern
truncation is valid because at this speed only lower columns can enter.
-/
namespace Rule30.Complexity.West.Wheel
open BlankCode

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 9000

def readAt (x : Nat) (i : Int) := if i<0 then false else x.testBit i.toNat

theorem fromLeft (x d i : Nat) :
    (x <<< d).testBit i=readAt x (↑i-↑d) := by
  rw [Nat.testBit_shiftLeft,readAt]
  split
  next h => simp [show ¬d≤i by omega]
  next h =>
    simp [show d≤i by omega,show (↑i-↑d : Int).toNat=i-d by omega]

theorem describe (k : Fin 16) (t : Nat) (i : Int) (h : i≤400) :
    rim (board k) t i=readAt (spin (literal k) t) i := by
  induction t generalizing i with
  | zero => simp [rim,run,board,spin,readAt]
  | succ t ih =>
    rw [follow,ih _ (by omega),ih _ (by omega),ih _ h,spin]
    by_cases p : i<0
    · simp [readAt,p,show i-2<0 by omega,show i-1<0 by omega]
    obtain ⟨j,rfl⟩ : ∃j : Nat,i=↑j := ⟨i.toNat,by omega⟩
    conv =>
      rhs
      rw [readAt,if_neg (by omega),Int.toNat_ofNat,stepWord,Nat.testBit_mod_two_pow,
        decide_eq_true (by omega : j<401),Bool.true_and,Nat.testBit_xor,Nat.testBit_or,
        fromLeft,fromLeft]
    simp [readAt,p]

theorem blanks (k : Fin 16) (i : Int) (h : i<0 ∨ 119≤i) : board k i=false := by
  rw [board]
  split
  · rfl
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (finite k)
      (Nat.pow_le_pow_right (by decide) (by omega)))

theorem start (k : Fin 16) (i : Nat) (h : i≤400) :
    rim (board k) 512 i=cell i (phase k) := by
  have p : phase k<16 := Nat.mod_lt _ (by decide)
  rw [describe _ _ _ (by omega),align,readAt,if_neg (by omega),Int.toNat_ofNat,
    entry,truthBit _ (by omega),Nat.testBit_mod_two_pow,
    decide_eq_true (by omega : 16*i+phase k<16*401),Bool.true_and,cell,Nat.mod_eq_of_lt p]

end Rule30.Complexity.West.Wheel
