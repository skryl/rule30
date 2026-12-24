import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainLatch

/-! A finite phase word can request any finite prefix of the
clear/invert operations. Appending a command does not affect
any earlier observed mode or the two operands of its update. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain

def append (n w : Nat) (b : Bool) :=
  if instruction n w=b then w else w+count (n+1)

def program (bit : Bool) (f : Nat → Bool) : Nat → Nat
  | 0 => bit.toNat
  | n+1 => append n (program bit f n) (f n)

theorem change (n w : Nat) :
    instruction n (w+count (n+1))=(!instruction n w) :=
  flip _ _ _ (Nat.le_trans (threshold n) (Nat.le_succ _))

theorem requested (n w : Nat) (b : Bool) : instruction n (append n w b)=b := by
  rw [append]
  split
  · assumption
  rename_i a
  rw [change]
  exact (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ a

theorem intact (n i w : Nat) (l : i<n) (b : Bool) :
    instruction i (append n w b)=instruction i w ∧ old i (append n w b)=old i w ∧
      new i (append n w b)=new i w := by
  rw [append]
  split
  · exact ⟨rfl,rfl,rfl⟩
  exact preserved i (n+1) w (by omega)

theorem length (bit : Bool) (f : Nat → Bool) (n : Nat) :
    program bit f n<count (n+1) := by
  induction n with
  | zero => rw [program];cases bit <;> decide
  | succ n ih =>
    rw [program,append,double (n+1)]
    split <;> omega

theorem realizes (bit : Bool) (f : Nat → Bool) (n i : Nat) (l : i<n) :
    instruction i (program bit f n)=f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [program]
    by_cases g : i=n
    · subst i;exact requested _ _ _
    rw [(intact n i _ (by omega) _).1]
    exact ih (by omega)

theorem actual (bit : Bool) (f : Nat → Bool) (n i : Nat) (l : i<n) :
    let w := program bit f n
    state (i+1) (arrive i+1) w=f i ∧ new i w=applyMode (f i) (old i w) := by
  have h := realizes bit f n i l
  exact ⟨h,(execute _ _).1.trans (congrArg (fun b => applyMode b (old i (program bit f n))) h)⟩

theorem uniform (bit : Bool) (f : Nat → Bool) (n : Nat) (j : Int)
    (l : j<0 ∨ 13+8*↑(count (n+1))≤j) : deck (program bit f n) j=false := by
  have g := length bit f n
  exact finite _ _ (by omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
