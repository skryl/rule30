import Rule30.CouplerStripeSelectBankVotePivotCycle

/-! A 17-tick controlled increment on the actual
cells. At every stamp the phase b adds into the pair c,d from
low to high, preserving b. The corrected scan output participates
in this gate on update stamps. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Pivot
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def word3 (b c d : Bool) := Triple.pack (word true true true true <<< 11) d c b

variable {x : Row} {b c : Bool}

theorem literal (h : State x b c) (i : Nat) :
    x (-14+↑i)=(word3 b c (x (-14))).testBit i := by
  have lo : ∀b c d : Bool,(word3 b c d).testBit 0=d ∧
      (word3 b c d).testBit 1=c ∧ (word3 b c d).testBit 2=b := by decide +kernel
  have hi : ∀b c d : Bool,word3 b c d >>> 3=word true true true true <<< 11 := by decide +kernel
  obtain ⟨u,v,w⟩ := lo b c (x (-14))
  by_cases l : i<3
  · obtain rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 := by omega
    · exact u.symm
    · exact h.payload.trans v.symm
    exact h.phase.trans w.symm
  have e := congrArg (fun z : Nat => z.testBit (i-3)) (hi b c (x (-14)))
  simp only [Nat.testBit_shiftRight,show 3+(i-3)=i by omega] at e
  rw [e,Nat.testBit_shiftLeft,h.fixed _ (by omega),Depth.base,seed]
  by_cases p : 14≤i
  · rw [if_pos (by omega),decide_eq_true (by omega),Bool.true_and,
      show (-14+↑i:Int).toNat=i-3-11 by omega]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.false_and]

theorem sample (h : State x b c) (t i : Nat) :
    right x t (-14+↑i)=(Select.evolve (word3 b c (x (-14))) t).testBit i :=
  Select.sound (show Select.Match x (-14) (word3 b c (x (-14))) (i+2*t+1)
    from fun j _ => literal h j) t i (by omega)

structure Gate (x : Row) (b c : Bool) : Prop where
  source : right x 9 (-13)=(c ^^ b)
  hold : right x 9 (-12)=b
  opens : b=true → right x 10 (-12)=false ∧ right x 11 (-13)=(!c)
  low : right x 17 (-13)=(c ^^ b)
  high : right x 17 (-14)=(x (-14) ^^ (c && b))
  unchanged : right x 17 (-12)=b

theorem gate (h : State x b c) : Gate x b c := by
  have t : ∀b c d : Bool,
      let f := Select.evolve (word3 b c d)
      (f 9).testBit 1=(c ^^ b) ∧ (f 9).testBit 2=b ∧
      (b=true → (f 10).testBit 2=false ∧ (f 11).testBit 1=(!c)) ∧
      (f 17).testBit 1=(c ^^ b) ∧ (f 17).testBit 0=(d ^^ (c && b)) ∧
      (f 17).testBit 2=b := by decide +kernel
  obtain ⟨u,v,w,r,s,m⟩ := t b c (x (-14))
  exact ⟨(sample h 9 1).trans u,(sample h 9 2).trans v,
    fun e => ⟨(sample h 10 2).trans (w e).1,(sample h 11 1).trans (w e).2⟩,
    (sample h 17 1).trans r,(sample h 17 0).trans s,(sample h 17 2).trans m⟩

end Rule30.WriteChain.Select.Bank.Vote.Pivot
