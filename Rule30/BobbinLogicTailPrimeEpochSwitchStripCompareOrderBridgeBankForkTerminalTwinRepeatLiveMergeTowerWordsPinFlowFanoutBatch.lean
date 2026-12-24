import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutSelect

/-! A single tick contains arbitrarily many simultaneous,
pairwise disjoint updates from the same one-bit comparison. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout

def extent (r m : Nat) := r+8*2^m

structure Batch (x y : Row) (h pin : Int) (r m a t : Nat) (f : Nat → Int) : Prop where
  limits : ∀i : Nat,i<a → h+↑r≤f i ∧ f i<h+↑(extent r m)
  disjoint : ∀i j : Nat,i<j → j<a → f i+4≤f j
  writes : ∀i : Nat,i<a → Decision x y pin t (f i)

variable {x y : Row} {h pin : Int} {s k t r m a : Nat}

theorem choose (q : ∀i : Int,i≠pin → x i=y i) (e : a≤active x y h r m t) :
    ∃f : Nat → Int,Batch x y h pin r m a t f := by
  obtain ⟨g,b,d⟩ := bands e
  have z (i : Nat) (u : i<a) : ∃j : Int,
      band h r (g i)≤j ∧ j≤band h r (g i)+4 ∧ fresh x y t j :=
    (all _ _ _ _).mp (by rw [event,if_pos (b i u).2])
  let f := fun i => if v : i<a then Classical.choose (z i v) else h
  have w (i : Nat) (u : i<a) :
      band h r (g i)≤f i ∧ f i≤band h r (g i)+4 ∧ fresh x y t (f i) := by
    unfold f
    rw [dif_pos u]
    exact Classical.choose_spec (z i u)
  refine ⟨f,?_,?_,fun i u => decision q (w i u).2.2⟩
  · intro i u
    have l := (b i u).1
    obtain ⟨c,v,_⟩ := w i u
    unfold band offset at c v
    unfold extent
    omega
  intro i j l u
  have c := (w i (by omega)).2.1
  have v := (w j u).1
  have a := d i j l u
  unfold band offset at c v
  omega

theorem simultaneous (p : Source x y h s k) (q : ∀i : Int,i≠pin → x i=y i)
    (l : s≤t) (r a : Nat) : ∃u : Nat,t≤u ∧ u<t+window k r (scales k r a) ∧
      ∃f : Nat → Int,Batch x y h pin r (scales k r a) a u f := by
  obtain ⟨u,b,c,e⟩ := peak p l r a
  exact ⟨u,b,c,choose q e⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
