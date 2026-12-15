import Rule30.QuickStopFreeLookMask

/-! Each real step on sites 21 through 33 pulls a surviving bit
in the packed mask back to the previous physical row. -/
namespace Rule30.Quick.Stop.Free.Port.Look
open Fresh

def index (x : Row) := window x 21 13
def word (x : Row) := index x%512

variable {x : Row} {z c : Nat}

theorem small (x : Row) : word x<512 := Nat.mod_lt _ (by decide)
theorem read (x : Row) {i : Nat} (l : i<9) : (word x).testBit i=x (21+↑i) := by
  rw [word,show 512=2^9 by decide,←Agree.truncate _ _ i l,index,window_bit _ _ (by omega)]

theorem low (x : Row) : word x%128=operand x := by
  apply equal_bits (Nat.mod_lt _ (by decide : 0<2^7)) (operand_lt x)
  intro j l
  rw [←Agree.truncate _ _ _ l,read _ (by omega),bit _ l]

theorem tell (x : Row) : forecast (word x)=prediction x := by
  rw [forecast,read _ (by decide),read _ (by decide),read _ (by decide),
    read _ (by decide),read _ (by decide),read _ (by decide)]
  rfl

theorem answer (x : Row) : actual (word x)=result x := by
  rw [actual,low]
  rfl

theorem spread (a : z.testBit (word x)=true) : (mask z).testBit (index x)=true := by
  have u : index x<8192 := window_lt x 21 13
  rw [mask,show index x=2^9*(index x/512)+word x by unfold word;omega]
  exact packed_bit (by omega) a

theorem terminal (a : Case c) (h : result x=c) :
    (mask (target c)).testBit (index x)=true :=
  spread ((tables a ⟨_,small x⟩).1 ((answer x).trans h))

theorem wrong_bit (a : Case c) (h : prediction x≠c) :
    (mask (wrong c)).testBit (index x)=true :=
  spread ((tables a ⟨_,small x⟩).2 (by dsimp;rw [tell];exact h))

private theorem overlap (x : Row) :
    window x 20 15%2^14=2*index x+(x 20).toNat := by
  have u : index x<8192 := window_lt x 21 13
  have b : (x 20).toNat<2 := by cases x 20 <;> decide
  apply equal_bits (Nat.mod_lt _ (by decide : 0<2^14)) (by omega)
  intro j h
  rw [←Agree.truncate _ _ _ h,window_bit _ _ (by omega)]
  cases j with
  | zero =>
    rw [Nat.testBit_zero]
    change x 20=_
    cases x 20 <;> simp <;> omega
  | succ j =>
    rw [Nat.testBit_succ,show (2*index x+(x 20).toNat)/2=index x by omega,
      index,window_bit _ _ (by omega)]
    congr 1;omega

private theorem back (e : z.testBit (index (step x))=true) :
    (pre 13 z (x 20).toNat).testBit (index x)=true := by
  apply pre_bit (window_lt x 21 13) (window_lt (step x) 21 13)
    (window_lt x 20 15) (overlap x) e
  intro i l
  rw [window_bit _ _ l,step,window_bit _ _ (by omega),window_bit _ _ (by omega),
    window_bit _ _ (by omega)]
  congr 2 <;> omega

theorem prior (a : Primed x) (e : delay x=0) (h : z.testBit (index (run x 11))=true) :
    (pull z 11).testBit (index x)=true := by
  have v (r t : Nat) (b : t+r=11) :
      (pull z r).testBit (index (run x t))=true := by
    induction r generalizing t with
    | zero => rw [show t=11 by omega];exact h
    | succ r ih =>
      have g : run x t 20=(0x66f:Nat).testBit (phase (r+1)) := by
        have q := Lead.sense a (t:=t) (by omega) (by rw [e];change t≤11;omega)
        rw [e,if_neg (by change t≠11;omega)] at q
        rw [show phase (r+1)=t%11 by unfold phase;omega]
        exact congrArg Prod.snd q
      rw [pull,←g]
      exact back (ih (t+1) (by omega))
  exact v 11 0 rfl

theorem cycle (a : Primed x) (e : delay x=0) (h : z.testBit (index (run x 11))=true) :
    (miss z).testBit (index x)=true := by
  rw [miss,Nat.testBit_and,prior a e h,Bool.and_true]
  exact terminal (Or.inl rfl) (by rw [result,e,if_pos rfl])

end Rule30.Quick.Stop.Free.Port.Look
