import Rule30.QuickStopFreeFreshPre

/-! Split a real row after its seven-cell operand. The packed
upper window begins at site 28. Only site 20 to the west and
one unconstrained bit to the east enter the next row. -/
namespace Rule30.Quick.Stop.Free.Port.Fresh

def window (x : Row) (r : Int) (n : Nat) :=
  Watched.pack (List.ofFn (fun i : Fin n => x (r+↑i.val)))%2^n

theorem window_lt (x : Row) (r : Int) (n : Nat) : window x r n<2^n :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem operand_lt (x : Row) : operand x<2^7 :=
  Nat.mod_lt _ (by decide : 0<128)

variable {x : Row} {t i n z : Nat}

theorem window_bit (x : Row) (r : Int) (a : i<n) :
    (window x r n).testBit i=x (r+↑i) := by
  simp [window,a,Watched.pack_bit,List.getElem?_eq_getElem]

private theorem operand_last (x : Row) : operand x >>> 6=(x 27).toNat := by
  have a := operand_lt x
  have h : (operand x).testBit 6=x 27 := bit x (by decide)
  rw [Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_to_div_mod] at h
  cases g : x 27 <;> rw [g] at h <;> simp at h ⊢ <;> omega

private theorem overlap (x : Row) (n : Nat) :
    window x 27 (n+2)%2^(n+1)=2*window x 28 n+(operand x >>> 6) := by
  rw [operand_last]
  have u := window_lt x 28 n
  have g : (x 27).toNat<2 := by cases x 27 <;> decide
  apply equal_bits (Nat.mod_lt _ (Nat.two_pow_pos _)) (by rw [Nat.pow_succ];omega)
  intro j h
  rw [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and,window_bit _ _ (by omega)]
  cases j with
  | zero =>
    rw [Nat.testBit_zero,show (27:Int)+↑(0:Nat)=27 by decide]
    cases x 27 <;> simp <;> omega
  | succ j =>
    rw [Nat.testBit_succ,show (2*window x 28 n+(x 27).toNat)/2=window x 28 n by omega,
      window_bit _ _ (by omega)]
    congr 1;omega

theorem pre_row (e : z.testBit (window (step x) 28 n)=true) :
    (pre n z (operand x >>> 6)).testBit (window x 28 n)=true := by
  apply pre_bit (window_lt _ _ _) (window_lt _ _ _) (window_lt _ _ _) (overlap x n) e
  intro i l
  rw [window_bit _ _ l,step,window_bit _ _ (by omega),window_bit _ _ (by omega),
    window_bit _ _ (by omega)]
  congr 2 <;> omega

theorem first_bit (x : Row) (a : 0<n) : window x 28 n%2=(x 28).toNat := by
  have h : (window x 28 n).testBit 0=x 28 := window_bit x 28 a
  cases g : x 28 <;> rw [g] at h <;> simp at h ⊢ <;> omega

private theorem left_bit (x : Row) (h : i<7) :
    (2*operand x+(x 20).toNat).testBit i=x (21+↑i-1) := by
  have g : (x 20).toNat<2 := by cases x 20 <;> decide
  cases i with
  | zero =>
    rw [Nat.testBit_zero,show (21:Int)+↑(0:Nat)-1=20 by decide]
    cases x 20 <;> simp <;> omega
  | succ i =>
    rw [Nat.testBit_succ,show (2*operand x+(x 20).toNat)/2=operand x by omega,
      bit _ (by omega)]
    congr 1;omega

private theorem right_bit (x : Row) (h : i<7) :
    (operand x >>> 1 ||| ((x 28).toNat <<< 6)).testBit i=x (21+↑i+1) := by
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases u : i=6
  · subst i
    rw [Nat.testBit_lt_two_pow (operand_lt x),Bool.false_or]
    change (true && (x 28).toNat.testBit 0)=x 28
    cases x 28 <;> decide
  rw [bit _ (by omega),decide_eq_false (by omega),Bool.false_and,Bool.or_false]
  congr 1;omega

theorem out_row (g : x 20=(0x66f:Nat).testBit t) (a : 0<n) :
    operand (step x)=out t (operand x) (window x 28 n%2) := by
  rw [out,←g,first_bit x a]
  apply equal_bits (operand_lt _) (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro i h
  rw [bit _ h,step,localRule,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and,
    Nat.testBit_xor,left_bit x h,Nat.or_assoc,Nat.testBit_or,bit _ h]
  rw [show lowWidth-1=6 by decide,right_bit _ h]

end Rule30.Quick.Stop.Free.Port.Fresh
