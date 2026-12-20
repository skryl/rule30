import Rule30.BlankCodeGreedy
import Rule30.BlankCodeSmall

/-!
From tick 17 onward, even free placement of identical words of
length 2 through 7 is impossible. For the only four possible
13-cell edges at tick 14, append three arbitrary cells, advance
three ticks, then try the greedy test on these sixteen cells.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

def prefix16 (z : Nat) : Nat := ((z <<< 2) ^^^ ((z <<< 1) ||| z)) % 2^16

theorem next16 (a : Edge x b) :
    word (step x) (b-1) 16 = prefix16 (word x b 16) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [prefix16,Nat.testBit_mod_two_pow]
  by_cases small : j<16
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
  · rw [← Nat.mod_eq_of_lt (short (step x) (b-1) 16),Nat.testBit_mod_two_pow]
    simp [small]

def lead16 (z : Nat) : Nat → Nat
  | 0 => z
  | k+1 => prefix16 (lead16 z k)

set_option maxHeartbeats 3000000 in
theorem Copies.narrow {S : Int → Prop} (a : Edge x b) (h : 17≤t) (p : 2≤m)
    (q : Copies m (run x t) (b-↑t) S) : 8≤m := by
  apply Classical.byContradiction
  intro no
  let y := run x (t-3)
  let c := b-↑(t-3)
  have e : Edge y c := a.after _
  have path (k : Nat) : word (run y k) (c-↑k) 16 = lead16 (word y c 16) k := by
    induction k with
    | zero => simp [lead16,run]
    | succ k ih =>
      rw [run,show c-↑(k+1)=c-↑k-1 by omega,next16 (e.after k),ih,lead16]
  have z := path 3
  unfold y c at z
  rw [←run_add,Nat.sub_add_cancel (by omega),show b-↑(t-3:Nat)-↑(3:Nat)=b-↑t by omega] at z
  change word (run x t) (b-↑t) 16 = lead16 (word y c 16) 3 at z
  have w : word y c 16 % 8192 = word y c 13 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show (8192:Nat)=2^13 by rfl,Nat.testBit_mod_two_pow]
    by_cases r : i<13
    · rw [decide_eq_true r,Bool.true_and,word_bit _ _ (by omega),word_bit _ _ r]
    rw [←Nat.mod_eq_of_lt (short y c 13),Nat.testBit_mod_two_pow]
    simp [r]
  have f : ∃i : Fin 4, [1811,4987,5755,6675][i.val]?.getD 0=word y c 13 := by
    rcases values (t:=t-3) a (by omega) with k|k|k|k
    · exact ⟨0,k.symm⟩
    · exact ⟨1,k.symm⟩
    · exact ⟨2,k.symm⟩
    · exact ⟨3,k.symm⟩
  obtain ⟨i,r⟩ := f
  have check : ∀i : Fin 4,∀j : Fin 8,∀u : Fin 8,2≤u.val →
      let z := lead16 ([1811,4987,5755,6675][i.val]?.getD 0+8192*j.val) 3
      BlankCode.greedy z.testBit u.val 16 16 0=false := by decide +kernel
  have small := short y c 16
  let j : Fin 8 := ⟨word y c 16 / 8192,by omega⟩
  have val : j.val=word y c 16 / 8192 := rfl
  have fail := check i j ⟨m,by omega⟩ p
  rw [r,show word y c 13+8192*j.val=word y c 16 by omega,←z] at fail
  have accepted := q.greedy (n:=16) (f:=(word (run x t) (b-↑t) 16).testBit) (by omega)
    (a.after _) (fun _ d => word_bit _ _ d) 16 0 (by rw [Int.natCast_zero];exact q.start q.first)
  exact Bool.false_ne_true (fail.symm.trans accepted)

end Rule30.BlankCode
