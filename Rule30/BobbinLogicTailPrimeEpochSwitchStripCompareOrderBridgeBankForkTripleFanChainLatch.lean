import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainSchedule

/-! As higher phase bits are added, the entire sampled history
of each earlier command is fixed. This includes both the old
and new values of the latch operated by the command. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain

theorem storedAgain (n m t w : Nat) (d : n<m) (l : ready n≤t) :
    state n t (w+count m)=state n t w := by
  induction m generalizing w with
  | zero => omega
  | succ m ih =>
    by_cases e : n=m
    · subst m
      simpa only [Nat.mul_one] using repeated n t w 1 l
    rw [double,←Nat.add_assoc,ih _ (by omega),ih _ (by omega)]

theorem latched (n m t w : Nat) (d : n<m) (l : stable n≤t) :
    memory n t (w+count m)=memory n t w := by
  have a : ready n≤start n := by unfold start;omega
  have g : ∃u : Nat,start n≤u ∧ u+2≤t ∧ state n u w=false := by
    cases h : state n (start n) w with
    | false => exact ⟨start n,by omega,by unfold stable at l;omega,h⟩
    | true =>
      refine ⟨start n+width n,by omega,by unfold stable at l;omega,?_⟩
      rw [state,Trio.bit,(active n _ _ a).flip]
      rw [state,Trio.bit] at h
      rw [h]
      rfl
  obtain ⟨u,h,b,y⟩ := g
  clear l
  induction b with
  | refl =>
    rw [latch _ _ _ h,latch _ _ _ h,storedAgain n m u w d (by omega),y]
    rfl
  | step b ih =>
    rename_i v
    have z : start n+2≤v := Nat.le_trans (Nat.add_le_add_right h 2) b
    have e : start n≤v-1 := by omega
    have q := latch n (v-1) (w+count m) e
    have p := latch n (v-1) w e
    rw [show v-1+2=v+1 by omega,show v-1+1=v by omega] at q p
    rw [q,p,storedAgain n m _ _ d (by omega),ih]

theorem valid {n t s u v : Nat} (g : Timing n t s u v) :
    t+4≤u ∧ stable (n+1)+4≤u ∧ u≤v := by
  have a := g.settled
  have h := g.adjustment
  have c := g.earlier
  have b := g.distance
  omega

theorem settled (n : Nat) : stable (n+1)≤arrive n :=
  Nat.le_trans (Nat.le_add_right _ 4)
    (Nat.le_trans (valid (common n)).2.1 (valid (common n)).2.2)

theorem threshold (n : Nat) : ready (n+1)≤arrive n := by
  have h := settled n
  unfold stable start at h
  omega

def instruction (n w : Nat) := state (n+1) (arrive n+1) w

def old (n w : Nat) := memory (n+1) (arrive n+2) w

def new (n w : Nat) := memory (n+1) (arrive n+3) w

theorem execute (n w : Nat) :
    new n w=applyMode (instruction n w) (old n w) ∧
    memory (n+1) (arrive n+4) w=applyMode (state (n+1) (arrive n+2) w) (new n w) := by
  have h := settled n
  unfold stable at h
  exact followingStep _ _ _ (by omega)

theorem preserved (n m w : Nat) (d : n+1<m) :
    instruction n (w+count m)=instruction n w ∧ old n (w+count m)=old n w ∧
      new n (w+count m)=new n w := by
  have h := threshold n
  have g := settled n
  exact ⟨storedAgain _ _ _ _ d (by omega),latched _ _ _ _ d (by omega),
    latched _ _ _ _ d (by omega)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
