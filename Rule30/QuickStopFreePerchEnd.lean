import Rule30.QuickStopFreePerchTable

/-! The terminal seven-bit reading is 42. The next eight bits
locate its lift to a known permanent waiting state, or put it
in the terminal set whose preimage is empty. -/
namespace Rule30.Quick.Stop.Free.Port.Perch
open Fresh

variable {p i : Nat} {x : Row}

private theorem repeat_bit (a : p<2^(8+i)) (h : outside.testBit (p%256)=true) :
    (tile i).testBit p=true := by
  induction i generalizing p with
  | zero =>
    rw [Nat.mod_eq_of_lt a] at h
    exact h
  | succ i ih =>
    rw [tile,duplicate,Nat.testBit_or]
    by_cases c : p<2^(8+i)
    · simp [ih c h]
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
    rw [show 8+(i+1)=8+i+1 by omega,Nat.pow_succ] at a
    rw [Nat.pow_add,show 2^8=256 by decide,Nat.add_comm,Nat.add_mul_mod_self_left] at h
    simp [Nat.add_sub_cancel_left,ih (p:=q) (by omega) h]

private theorem sealed : ∀ p : Fin 256, outside.testBit p.val=false →
    locate p.val<(state false).size ∧
    0xa5a8e+2^20*42+2^27*p.val=(state false).get (locate p.val) := by
  decide +kernel

theorem terminal (a : Primed x) (h : operand x=42) (b : ¬ Neutral x) :
    (tile 7).testBit (window x 28 15)=true := by
  apply repeat_bit (window_lt x 28 15)
  cases c : outside.testBit (window x 28 15%256)
  · obtain ⟨z,u,_⟩ := Upper.witness x 35
    have e : z%2^20=Map.key (Map.digit x)%2^20 :=
      Map.residue (fun i d => u i (by omega)) (fun i d => (Map.readProfile a).2 i (by omega))
    unfold Map.key at e
    rw [u.read (by decide),sample,Nat.shiftRight_eq_div_pow] at h
    have w : z/2^27%2^8=window x 28 15%2^8 := by
      apply Twenty.equal_mod
      intro j l
      rw [Nat.testBit_div_two_pow,←u _ (by omega),window_bit _ _ (by omega)]
      congr 1;omega
    obtain ⟨q,f⟩ := sealed ⟨_,Nat.mod_lt _ (by decide : 0<256)⟩ c
    dsimp only at q f
    apply False.elim
    apply b
    apply a.neutral (i:=⟨_,q⟩) u
    rw [←f]
    omega
  rfl

end Rule30.Quick.Stop.Free.Port.Perch
