import Rule30.BlankCodeLayout

/-!
From tick fourteen onward the first thirteen cells after a blank
western tail have only four possible values. None can begin a legal
tiling at a width from two through seven.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

def prefix13 (z : Nat) : Nat := ((z <<< 2) ^^^ ((z <<< 1) ||| z)) % 2^13

theorem next13 (a : Edge x b) :
    word (step x) (b-1) 13 = prefix13 (word x b 13) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [prefix13,Nat.testBit_mod_two_pow]
  by_cases small : j<13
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
  · rw [← Nat.mod_eq_of_lt (short (step x) (b-1) 13),Nat.testBit_mod_two_pow]
    simp [small]

def lead13 (z : Nat) : Nat → Nat
  | 0 => z
  | k+1 => prefix13 (lead13 z k)

theorem values (a : Edge x b) (h : 14≤t) :
    let z := word (run x t) (b-↑t) 13
    z=1811 ∨ z=4987 ∨ z=5755 ∨ z=6675 := by
  let y := run x (t-6)
  let c := b-↑(t-6)
  have e : Edge y c := a.after _
  have v : Mark y c := old_edge a (by omega)
  have path (k : Nat) : word (run y k) (c-↑k) 13 = lead13 (word y c 13) k := by
    induction k with
    | zero => simp [lead13,run]
    | succ k ih =>
      rw [run,show c-↑(k+1)=c-↑k-1 by omega,next13 (e.after k),ih,lead13]
  have w : word y c 13 % 256 = word y c 8 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show (256:Nat)=2^8 by rfl,Nat.testBit_mod_two_pow]
    by_cases r : i<8
    · rw [decide_eq_true r,Bool.true_and,word_bit _ _ (by omega),word_bit _ _ r]
    rw [←Nat.mod_eq_of_lt (short y c 8),Nat.testBit_mod_two_pow]
    simp [r]
  have short13 := short y c 13
  have ok : ∀i : Fin 32,∀ j : Bool,
      let z := lead13 ((if j then 19 else 123)+256*i.val) 6
      z=1811 ∨ z=4987 ∨ z=5755 ∨ z=6675 := by decide +kernel
  have eq := path 6
  unfold y c at eq
  rw [←run_add,Nat.sub_add_cancel (by omega),show b-↑(t-6:Nat)-↑(6:Nat)=b-↑t by omega] at eq
  change word (run x t) (b-↑t) 13 = lead13 (word y c 13) 6 at eq
  dsimp only
  rw [eq]
  let i : Fin 32 := ⟨word y c 13 / 256,by omega⟩
  have val : i.val=word y c 13 / 256 := rfl
  rcases v with l|l
  · rw [show word y c 13=(if true then 19 else 123)+256*i.val by simp only [↓reduceIte];omega]
    exact ok i true
  rw [show word y c 13=(if false then 19 else 123)+256*i.val by simp only [Bool.false_eq_true,↓reduceIte];omega]
  exact ok i false

theorem narrow (a : Edge x b) (h : 14≤t) (p : 2≤m)
    (q : Layout m (run x t) (b-↑t) s) : 8≤m := by
  apply Classical.byContradiction
  intro no
  let z := word (run x t) (b-↑t) 13
  have ok : ∀i : Fin 4, ∀n : Fin 8, 2≤n.val →
      let u := [1811,4987,5755,6675][i.val]?.getD 0
      ¬∀j : Fin 13, u.testBit j.val =
        (u.testBit (j.val/n.val*n.val) && u.testBit (j.val%n.val)) := by decide +kernel
  have f : ∃i : Fin 4, [1811,4987,5755,6675][i.val]?.getD 0=z := by
    rcases values a h with k|k|k|k
    · exact ⟨0,k.symm⟩
    · exact ⟨1,k.symm⟩
    · exact ⟨2,k.symm⟩
    · exact ⟨3,k.symm⟩
  obtain ⟨i,r⟩ := f
  have fail := ok i ⟨m,by omega⟩ p
  rw [r] at fail
  apply fail
  intro j
  have lo := Nat.div_mul_le_self j.val m
  have hi := Nat.mod_lt j.val (show 0<m by omega)
  change z.testBit j.val = (z.testBit (j.val/m*m) && z.testBit (j.val%m))
  unfold z
  rw [word_bit _ _ j.isLt,word_bit _ _ (by omega),word_bit _ _ (by omega),q.blocks (a.after _) (by omega)]

end Rule30.BlankCode
