import Rule30.DoublePulseReset

/-!
At the end of the reset the first ten sites are known. The farthest
site remains high until the control reaches it, so the next ten
states in the window are independent of all higher bits. The table
checks both possibilities for the one new bit on each step.
-/
namespace Rule30.Double.Pulse

private def model (t : Fin 4) : Nat → Nat
  | 0 => 2*682+(slot t 10).toNat
  | k+1 => (2*H (model t k)+(slot t (9-k)).toNat)%2048

private theorem steer_table : ∀ t : Fin 4, t.val≠0 → ∀ k : Fin 10, ∀ v : Fin 2,
    (2*H (model t k.val+2048*v.val)+(slot t (9-k.val)).toNat)%2048 =
      model t (k.val+1) := by
  decide +kernel

private theorem steer {m q : Nat} {t : Fin 4} (nz : t.val≠0) (l : m<10)
    (e : q%2048=model t m) :
    (2*H q+(slot t (9-m)).toNat)%2048=model t (m+1) := by
  obtain ⟨v,h⟩ := Guard.extend (w:=11) e 1
  have a : H q%1024=H (model t m+2048*v.val)%1024 :=
    H_low (m:=10) (by decide) h
  have f := steer_table t nz ⟨m,l⟩ v
  change (2*H (model t m+2048*v.val)+(slot t (9-m)).toNat)%2048=model t (m+1) at f
  omega

private theorem modeled (x n : Nat) (tag : Nat → Fin 4) {j : Nat}
    (le : j≤n) (nz : (tag j).val≠0) (k : Nat) (l : k≤10) :
    rayWord x n tag (64*j+(10-k))%2048=model (tag j) k := by
  induction k with
  | zero =>
    have a := reset x n tag le nz
    rw [Nat.shiftRight_eq_div_pow] at a
    have b : (rayWord x n tag (64*j+10)).testBit 0 = slot (tag j) 10 := by
      rw [rayWord,path_bit (by omega),sample_at tag le (by decide)]
    rw [Nat.sub_zero,model,← b,Nat.testBit_zero]
    by_cases p : rayWord x n tag (64*j+10)%2=1
    · rw [decide_eq_true p,Bool.toNat_true]
      omega
    rw [decide_eq_false p,Bool.toNat_false]
    omega
  | succ k ih =>
    have a := steer nz (show k<10 by omega) (ih (by omega))
    rw [rayWord,path_step (by omega),sample_at tag le (by omega),
      show 10-(k+1)=9-k by omega, show 64*j+(9-k)+1=64*j+(10-k) by omega]
    exact a

theorem final_word (x n : Nat) (tag : Nat → Fin 4) {j : Nat}
    (le : j≤n) (nz : (tag j).val≠0) :
    rayWord x n tag (64*j)%2048 = 167+512*(3-(tag j).val) := by
  have h : ∀ t : Fin 4, t.val≠0 → model t 10=167+512*(3-t.val) := by decide +kernel
  exact (modeled x n tag le nz 10 (by decide)).trans (h _ nz)

theorem no_early_word (x n : Nat) (tag : Nat → Fin 4) {i j : Nat}
    (le : j≤n) (nz : (tag j).val≠0) (s : 0<i) (l : i≤10) :
    rayWord x n tag (64*j+i)%512 ≠ 167 := by
  have h : ∀ t : Fin 4, t.val≠0 → ∀ k : Fin 10, model t k.val%512≠167 := by
    decide +kernel
  have e := modeled x n tag le nz (10-i) (by omega)
  rw [show 10-(10-i)=i by omega] at e
  have f : model (tag j) (10-i)%512≠167 := h _ nz ⟨10-i,by omega⟩
  omega

end Rule30.Double.Pulse
