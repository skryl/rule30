import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrio

/-! Partition the higher register's half-period into four equal
intervals. Some common offset must have odd write parity, since
the register itself complements after these four intervals. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio

def odd (a b c d : Bool) := (a ^^ b) ^^ (c ^^ d)

def parity (f : Nat → Bool) (u p : Nat) :=
  odd (f u) (f (u+p)) (f (u+(p+p))) (f (u+p+(p+p)))

variable {x : Row} {s i j k p u : Nat}

private theorem plus (a b c d r t v w : Bool) :
    odd (a ^^ r) (b ^^ t) (c ^^ v) (d ^^ w)=(odd a b c d ^^ odd r t v w) := by
  simp only [odd,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem shift (a : Window x s i j k p) (l : s≤u) :
    parity (bit x k) (u+p) p=(!parity (bit x k) u p) := by
  rw [parity,parity,show u+p+p=u+(p+p) by omega,
    show u+(p+p)+(p+p)=u+cycle p by unfold cycle;omega,highFlip a l]
  exact (show ∀a b c d : Bool,odd b c d (!a)=(!odd a b c d) by decide) _ _ _ _

theorem sum (a : Window x s i j k p) (l : s≤u) :
    parity (bit x k) (u+1) p=(parity (bit x k) u p ^^ parity (pulse x k) u p) := by
  rw [parity,parity,parity,show u+1+p=u+p+1 by omega,
    show u+1+(p+p)=u+(p+p)+1 by omega,show u+p+1+(p+p)=u+p+(p+p)+1 by omega,
    operation a l,operation a (u:=u+p) (by omega),operation a (u:=u+(p+p)) (by omega),
    operation a (u:=u+p+(p+p)) (by omega),plus]

theorem witness (a : Window x s i j k p) (l : s≤u) :
    ∃v : Nat,u≤v ∧ v<u+p ∧ parity (pulse x k) v p=true := by
  apply Classical.byContradiction
  intro bad
  have e (v : Nat) (lo : u≤v) (hi : v≤u+p) :
      parity (bit x k) v p=parity (bit x k) u p := by
    induction lo with
    | refl => rfl
    | step lo ih =>
      rename_i v
      have z : parity (pulse x k) v p=false := by
        cases b : parity (pulse x k) v p with
        | false => rfl
        | true => exact False.elim (bad ⟨v,lo,by omega,b⟩)
      rw [sum a (Nat.le_trans l lo),z,Bool.xor_false,ih (by omega)]
  exact (show ∀b : Bool,(!b)≠b by decide) _
    ((shift a l).symm.trans (e _ (Nat.le_add_right _ _) (Nat.le_refl _)))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio
