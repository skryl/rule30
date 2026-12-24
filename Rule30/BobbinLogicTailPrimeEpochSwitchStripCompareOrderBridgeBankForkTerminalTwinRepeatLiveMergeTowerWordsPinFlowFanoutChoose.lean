import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutRepeat

/-! Keep an increasing subfamily with identical observed
bits in each of finitely many Boolean tests. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout

structure Subset (a b : Nat) (f : Nat → Nat) : Prop where
  into : ∀i : Nat,i<a → f i<b
  asc : ∀i j : Nat,i<j → j<a → f i<f j

theorem split (a : Nat) (v : Nat → Bool) :
    ∃f : Nat → Nat,Subset a (2*a) f ∧ ∀i j : Nat,i<a → j<a → v (f i)=v (f j) := by
  let w := fun c i => (v i ^^ c).toNat
  have s : total (2*a) (w false)+total (2*a) (w true)=2*a := by
    have z : (fun i => w false i+w true i)=(fun _ : Nat => 1) := by
      funext i
      exact (show ∀b : Bool,(b ^^ false).toNat+(b ^^ true).toNat=1 by decide) _
    rw [←add,z,constant,Nat.mul_one]
  have h : ∃c : Bool,a≤total (2*a) (w c) := by
    by_cases b : a≤total (2*a) (w false)
    · exact ⟨false,b⟩
    exact ⟨true,by omega⟩
  obtain ⟨c,e⟩ := h
  have r (i : Nat) : w c i≤1 := (show ∀b : Bool,b.toNat≤1 by decide) _
  obtain ⟨f,g,q⟩ := select r e
  refine ⟨f,⟨fun i l => (g i l).1,q⟩,?_⟩
  intro i j u v
  exact (show ∀b d c : Bool,(b ^^ c).toNat=1 → (d ^^ c).toNat=1 → b=d
    by decide) _ _ _ (g i u).2 (g j v).2

theorem combineTests (n a : Nat) (v : Nat → Nat → Bool) :
    ∃g : Nat → Nat,Subset a (2^n*a) g ∧
      ∀i j : Nat,i<a → j<a → ∀k : Nat,k<n → v k (g i)=v k (g j) := by
  induction n generalizing a with
  | zero =>
    refine ⟨id,⟨?_,?_⟩,?_⟩
    · simp
    · exact fun _ _ l _ => l
    intro _ _ _ _ _ l;omega
  | succ n ih =>
    obtain ⟨f,d,e⟩ := ih (2*a)
    obtain ⟨g,q,l⟩ := split a (fun i => v n (f i))
    rw [Nat.pow_succ,Nat.mul_assoc]
    refine ⟨fun i => f (g i),⟨fun i u => d.into _ (q.into i u),
      fun i j u b => d.asc _ _ (q.asc i j u b) (q.into j b)⟩,?_⟩
    intro i j u b k p
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with rfl|z
    · exact l i j u b
    exact e _ _ (q.into i u) (q.into j b) k z

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
