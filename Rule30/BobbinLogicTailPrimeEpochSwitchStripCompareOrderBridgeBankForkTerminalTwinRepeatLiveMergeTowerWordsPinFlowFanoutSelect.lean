import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutScale

/-! Exchange the order of counting to find a single
tick with many successful bands. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout

def active (x y : Row) (h : Int) (r m t : Nat) :=
  total (2^m) (fun b => event x y (band h r b) t)

variable {x y : Row} {h : Int} {s k t : Nat}

theorem average (p : Source x y h s k) (l : s≤t) (r m : Nat) :
    m*2^m≤total (window k r m) (fun u => active x y h r m (t+u)) := by
  have f := exchange (2^m) (window k r m)
    (fun b u => event x y (band h r b) (t+u))
  exact Nat.le_trans (sum p l (Nat.le_refl m) r) (Nat.le_of_eq f)

def scales (k r a : Nat) := size k r*a

theorem peak (p : Source x y h s k) (l : s≤t) (r a : Nat) :
    ∃u : Nat,t≤u ∧ u<t+window k r (scales k r a) ∧ a≤active x y h r (scales k r a) u := by
  have e : window k r (scales k r a)*a=scales k r a*2^scales k r a := by
    rw [window,Nat.mul_assoc,Nat.mul_comm _ a,←Nat.mul_assoc];rfl
  have q : 0<window k r (scales k r a) := by
    apply Nat.mul_pos _ (Nat.two_pow_pos _)
    unfold size
    omega
  obtain ⟨i,g,b⟩ := pick q a (Nat.le_trans (Nat.le_of_eq e) (average p l r (scales k r a)))
  exact ⟨t+i,by omega,by omega,b⟩

theorem select {n a : Nat} {f : Nat → Nat} (b : ∀i : Nat,f i≤1) (e : a≤total n f) :
    ∃g : Nat → Nat,(∀i : Nat,i<a → g i<n ∧ f (g i)=1) ∧
      ∀i j : Nat,i<j → j<a → g i<g j := by
  induction n generalizing a with
  | zero =>
    rw [total] at e
    exact ⟨fun _ => 0,fun _ h => False.elim (by omega),fun _ _ _ h => False.elim (by omega)⟩
  | succ n ih =>
    by_cases q : a≤total n f
    · obtain ⟨g,l,r⟩ := ih q
      exact ⟨g,fun i h => ⟨Nat.lt_succ_of_lt (l i h).1,(l i h).2⟩,r⟩
    rw [total] at e
    have h := b n
    obtain ⟨g,l,r⟩ := ih (a:=a-1) (by omega)
    refine ⟨fun i => if i<a-1 then g i else n,?_,?_⟩
    · intro i d
      dsimp only
      split
      next v => exact ⟨Nat.lt_succ_of_lt (l i v).1,(l i v).2⟩
      exact ⟨Nat.lt_succ_self _,by omega⟩
    intro i j u v
    dsimp only
    rw [if_pos (by omega)]
    split
    next d => exact r i j u d
    exact (l i (by omega)).1

theorem bands {r m a : Nat} (e : a≤active x y h r m t) :
    ∃g : Nat → Nat,(∀i : Nat,i<a → g i<2^m ∧ fired x y (band h r (g i)) t) ∧
      ∀i j : Nat,i<j → j<a → g i<g j := by
  have b (i : Nat) : event x y (band h r i) t≤1 := by
    unfold event;split <;> omega
  obtain ⟨g,l,z⟩ := select b e
  refine ⟨g,?_,z⟩
  intro i u
  obtain ⟨a,b⟩ := l i u
  unfold event at b
  split at b
  · exact ⟨a,by assumption⟩
  contradiction

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
