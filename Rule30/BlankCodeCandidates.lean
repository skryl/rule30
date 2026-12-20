import Rule30.BlankCodeStack

/-! There are only 24 possible leading eleven-bit words at tick seven. -/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

namespace Back

def prefix8 (z : Nat) : Nat := ((z <<< 2) ^^^ ((z <<< 1) ||| z)) % 2^8

theorem next8 (a : Edge x b) :
    word (step x) (b-1) 8 = prefix8 (word x b 8) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [prefix8,Nat.testBit_mod_two_pow]
  by_cases small : j<8
  · rw [decide_eq_true small,Bool.true_and,word_bit _ _ small,
      Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
      word_bit _ _ small,word_bit _ _ (by omega),word_bit _ _ (by omega),step,localRule]
    rcases show j=0 ∨ j=1 ∨ 2≤j by omega with rfl|rfl|large
    · simp [a.2 (b-1) (by omega),a.2 (b-1-1) (by omega)]
    · simp [a.2 (b-1) (by omega)]
    · simp only [decide_eq_true large,decide_eq_true (show 1 ≤ j by omega),
        Bool.true_and,ge_iff_le]
      rw [show b-1+↑j-1=b+↑(j-2) by omega,show b-1+↑j=b+↑(j-1) by omega,
          show b+↑(j-1)+1=b+↑j by omega]
  · rw [← Nat.mod_eq_of_lt (short (step x) (b-1) 8),Nat.testBit_mod_two_pow]
    simp [small]

def lead8 (z : Nat) : Nat → Nat
  | 0 => z
  | k+1 => prefix8 (lead8 z k)

def candidate (i : Fin 3) (j : Fin 8) :=
  [19,123,251][i.val]?.getD 0+256*j.val

theorem edge7 (a : Edge x b) :
    ∃i : Fin 3, ∃j : Fin 8, word (run x 7) (b-7) 11=candidate i j := by
  have path (k : Nat) : word (run x k) (b-↑k) 8 = lead8 (word x b 8) k := by
    induction k with
    | zero => simp [lead8,run]
    | succ k ih =>
      rw [run,show b-↑(k+1)=b-↑k-1 by omega,next8 (a.after k),ih,lead8]
  let y := run x 7
  let c := b-7
  have mod : word y c 11 % 256 = word y c 8 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show (256:Nat)=2^8 by rfl,Nat.testBit_mod_two_pow]
    by_cases r : i<8
    · rw [decide_eq_true r,Bool.true_and,word_bit _ _ (by omega),word_bit _ _ r]
    rw [←Nat.mod_eq_of_lt (short y c 8),Nat.testBit_mod_two_pow]
    simp [r]
  have check : ∀r : Fin 256,r.val%2=1 →
      lead8 r.val 7=19 ∨ lead8 r.val 7=123 ∨ lead8 r.val 7=251 := by decide +kernel
  have e := check ⟨_,short x b 8⟩ (by
    change word x b (7+1)%2=1
    rw [Center.Reverse.head,a.1];rfl)
  have u : word y c 8=lead8 (word x b 8) 7 := path 7
  have v : ∃i : Fin 3, word y c 8=[19,123,251][i.val]?.getD 0 := by
    rw [u]
    rcases e with t|t|t
    · exact ⟨0,t⟩
    · exact ⟨1,t⟩
    exact ⟨2,t⟩
  obtain ⟨i,r⟩ := v
  have g := short y c 11
  refine ⟨i,⟨word y c 11 / 256,by omega⟩,?_⟩
  change word y c 11=[19,123,251][i.val]?.getD 0+256*(word y c 11 / 256)
  omega

end Back

end Rule30.BlankCode
