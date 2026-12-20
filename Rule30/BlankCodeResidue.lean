import Rule30.BlankCodeCeiling

/-!
Extend the thirteen-site test to gaps of arbitrary length.
The carry state repeats after six more blanks, and both
admissibility conditions are invariant under this shift.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

namespace Back


theorem edge13 (a : Edge x b) :
    ∃i : Fin 3, ∃j : Fin 32, word (run x 7) (b-7) 13=option i j := by
  let y := run x 7
  let c := b-7
  have mod : word y c 13 % 2048 = word y c 11 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show (2048:Nat)=2^11 by rfl,Nat.testBit_mod_two_pow]
    by_cases r : i<11
    · rw [decide_eq_true r,Bool.true_and,word_bit _ _ (by omega),word_bit _ _ r]
    rw [←Nat.mod_eq_of_lt (short y c 11),Nat.testBit_mod_two_pow]
    simp [r]
  obtain ⟨i,j,p⟩ := edge7 a
  have k : word y c 11=candidate i j := p
  unfold candidate at k
  have g := short y c 13
  refine ⟨i,⟨j.val+8*(word y c 13 / 2048),by omega⟩,?_⟩
  change word y c 13=[19,123,251][i.val]?.getD 0+256*(j.val+8*(word y c 13 / 2048))
  omega

theorem reduce (i : Fin 3) (j : Fin 32) (g : Nat)
    (h : result (option i j) g=0) : passes (option i j) g := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    by_cases l : g<29
    · exact finiteTest i j ⟨g,l⟩ h
    have r : result (option i j) (g-6)=0 := by
      unfold result at h ⊢
      rw [show g=g-29+29 by omega,blanks (g-29) 29,ceiling i j] at h
      rw [show g-6=g-29+23 by omega,blanks (g-29) 23]
      exact h
    have p := ih (g-6) (by omega) r
    unfold passes at p ⊢
    omega

theorem accepted (f : Whole x b c) (g : Nat)
    (fin : c+7≤b-7+13+↑g+12)
    (off : ∀j : Nat,j<g → run x 7 (b-7+13+↑j)=false)
    (same : ∀j : Nat,j<13 → run x 7 (b-7+13+↑g+↑j)=run x 7 (b-7+↑j)) :
    passes (word (run x 7) (b-7) 13) g := by
  obtain ⟨u,v,m⟩ := edge13 f.first
  let w := option u v
  have a (j : Nat) (l : j<13) : w.testBit j=run x 7 (b-7+↑j) := by
    rw [←word_bit (run x 7) (b-7) l,m]
  rw [m]
  exact reduce u v g (pair f g 13 w 7 a (by omega) off same)

end Back

end Rule30.BlankCode
