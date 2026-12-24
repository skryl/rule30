import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTracePeriod

/-! A single moving site suffices along a subsequence.
The existence of this subsequence uses an infinite pigeonhole
argument. The full two-site observation schedule is effective. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace

def Often (a b : Bool) (j : Int) := ∀k : Nat,∃i : Nat,k<i ∧ site a b i=j

theorem frequent (a b : Bool) : ∃j : Int,(j= -26 ∨ j= -25) ∧ Often a b j := by
  by_cases g : Often a b (-26)
  · exact ⟨-26,Or.inl rfl,g⟩
  refine ⟨-25,Or.inr rfl,?_⟩
  intro k
  apply Classical.byContradiction
  intro f
  apply g
  intro n
  let i := k+n+1
  have l : k<i := by unfold i;omega
  refine ⟨i,by unfold i;omega,?_⟩
  rcases near (depth a b i) with h|h
  · exact h
  exact False.elim (f ⟨i,l,h⟩)

def select (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => f (select f n+1)

theorem sequence (a b : Bool) :
    ∃j : Int,∃r : Nat → Nat,(j= -26 ∨ j= -25) ∧ (∀i : Nat,site a b (r i)=j) ∧
      ∀i k : Nat,i<k → r i+1<r k := by
  obtain ⟨j,l,g⟩ := frequent a b
  let f := fun n => Classical.choose (g n)
  have h (n : Nat) : n<f n ∧ site a b (f n)=j := Classical.choose_spec (g n)
  refine ⟨j,select f,l,?_,?_⟩
  · intro i
    cases i <;> rw [select] <;> exact (h _).2
  intro i k u
  induction k with
  | zero => omega
  | succ k ih =>
    rw [show select f (k+1)=f (select f k+1) by rfl]
    have p := (h (select f k+1)).1
    by_cases e : i=k
    · subst i;exact p
    have q := ih (by omega)
    omega

def AllWords (f : Nat → Nat → Bool) :=
  ∀s k : Nat,∀v : Nat → Bool,∃m : Nat,s≤m ∧ ∀i : Nat,i<k → f m i=v i

theorem single (a b : Bool) :
    ∃j : Int,∃t : Nat → Nat,(j= -26 ∨ j= -25) ∧
      (∀i : Nat,0<t i) ∧ (∀i k : Nat,i<k → t i<t k) ∧
      AllWords (fun n i => sample a b n (t i) j) ∧
      AllWords (fun n i => sample a b n (t i-1) (j-1) ^^ sample a b n (t i) j) := by
  obtain ⟨j,r,l,q,g⟩ := sequence a b
  have p : ∀i k : Nat,i<k → r i<r k := by
    intro i k e
    have h := g i k e
    omega
  refine ⟨j,fun i => time a b (r i),l,fun i => positiveTime a b _,
    fun i k e => later a b (g i k e),?_,?_⟩
  · intro s k v
    obtain ⟨m,h,_,w⟩ := selected (values a b) r p s k v
    refine ⟨m,h,?_⟩
    intro i u
    rw [← q i]
    exact w i u
  intro s k v
  obtain ⟨m,h,_,w⟩ := selected (decisions a b) r p s k v
  refine ⟨m,h,?_⟩
  intro i u
  rw [← q i]
  exact w i u

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace
