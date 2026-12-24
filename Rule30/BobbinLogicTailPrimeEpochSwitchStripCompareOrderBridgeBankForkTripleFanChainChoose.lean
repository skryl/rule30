import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainFold

/-! Within eight candidate departure ticks, the current sender
has odd parity and its next destination needs an odd command.
The flight lag can be prescribed in advance. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain

theorem one (n t : Nat) (l : ready n≤t) :
    ∃v : Nat,t≤v ∧ v<t+4 ∧ demand n v=true := by
  apply Classical.byContradiction
  intro bad
  have g (v : Nat) (a : t≤v) (b : v<t+4) : full n (v+1)=full n v := by
    have e := (show ∀z : Bool,z≠true → z=false by decide) (demand n v)
      (fun f => bad ⟨v,a,b,f⟩)
    rw [successive _ _ (by omega),e,Bool.xor_false]
  have x := polarity n t l
  rw [g (t+3) (by omega) (by omega),g (t+2) (by omega) (by omega),
    g (t+1) (by omega) (by omega),g t (by omega) (by omega)] at x
  exact (show ∀a : Bool,a≠(!a) by decide) _ x

def matchAt (n d u : Nat) := full n u && demand (n+1) (u+d)

theorem coupled (n t d : Nat) (l : ready (n+1)≤t) :
    ∃u : Nat,t≤u ∧ u<t+8 ∧ matchAt n d u=true := by
  obtain ⟨v,a,b,h⟩ := one (n+1) (t+d) (by omega)
  let u := v-d
  have e : t≤u := by unfold u;omega
  rw [show v=u+d by unfold u;omega] at h
  cases y : full n u with
  | true =>
    exact ⟨u,e,by unfold u;omega,by rw [matchAt,y,h];rfl⟩
  | false =>
    have g := earlier n
    refine ⟨u+4,by omega,by unfold u;omega,?_⟩
    rw [matchAt,polarity _ _ (by omega),y,show u+4+d=u+d+4 by omega,
      regular _ _ (by omega),h]
    rfl

def first (n d t : Nat) : Nat → Nat
  | 0 => t
  | k+1 => if matchAt n d t then t else first n d (t+1) k

private theorem chosen (n d t k : Nat) (e : ∃u : Nat,t≤u ∧ u<t+k ∧ matchAt n d u=true) :
    let u := first n d t k
    t≤u ∧ u<t+k ∧ matchAt n d u=true := by
  induction k generalizing t with
  | zero => obtain ⟨u,l,h,_⟩ := e;omega
  | succ k ih =>
    dsimp only
    rw [first]
    split
    · exact ⟨Nat.le_refl _,by omega,by assumption⟩
    rename_i v
    obtain ⟨u,l,b,g⟩ := e
    have d : u≠t := by rintro rfl;exact v g
    obtain ⟨h,j,y⟩ := ih (t+1) ⟨u,by omega,by omega,g⟩
    exact ⟨by omega,by omega,y⟩

theorem timed (n t d : Nat) (l : ready (n+1)≤t) :
    let u := first n d t 8
    t≤u ∧ u<t+8 ∧ full n u=true ∧ demand (n+1) (u+d)=true := by
  obtain ⟨a,b,c⟩ := chosen n d t 8 (coupled n t d l)
  rw [matchAt,Bool.and_eq_true] at c
  exact ⟨a,b,c⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
