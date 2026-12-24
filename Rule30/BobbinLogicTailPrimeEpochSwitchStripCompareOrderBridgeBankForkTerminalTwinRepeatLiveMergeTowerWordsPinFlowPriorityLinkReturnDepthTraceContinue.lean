import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceSingle

/-! Agreement of arbitrary finite read histories is compatible
with all later finite decision words, on the very same seed.
Earlier computations near the controller remain identical. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace

def tail (f : Nat → Nat → Bool) (s k n i : Nat) := f (s+2^k*n) (k+i)

theorem tailBinary {f : Nat → Nat → Bool} (h : Binary f) (s k : Nat) :
    Binary (tail f s k) := by
  constructor
  · intro n i
    rw [tail,tail,Nat.mul_add,← Nat.pow_add,← Nat.add_assoc,h.flip]
  intro n i j l
  rw [tail,tail,Nat.mul_add,← Nat.pow_add,← Nat.add_assoc,h.same _ _ _ (by omega)]

def Common (a b : Bool) (s m width length : Nat) :=
  ∀t : Nat,t≤length → ∀j : Int,-26-↑width≤j → sample a b m t j=sample a b s t j

theorem matched (a b : Bool) (s n width length : Nat) :
    Common a b s (s+2^(width+2*length)*n) width length := by
  induction n with
  | zero => rw [Nat.mul_zero,Nat.add_zero];exact fun _ _ _ _ => rfl
  | succ n ih =>
    intro t h j g
    rw [Nat.mul_succ,← Nat.add_assoc]
    have l := (rank a b (width+2*length)).1
    exact (common a b _ _ _ _ (by unfold atDepth;omega)).trans (ih t h j g)

theorem future (a b : Bool) (s width length start count : Nat) (v : Nat → Bool) :
    let k := width+2*length
    ∃n : Nat,start≤n ∧ n<start+2^count ∧
      let m := s+2^k*n
      Common a b s m width length ∧
      ∀i : Nat,i<count → length<time a b (k+i) ∧ toggle a b m (k+i)=v i := by
  obtain ⟨n,l,g,r⟩ := every (tailBinary (decisions a b) s (width+2*length)) start count v
  refine ⟨n,l,g,matched a b s n width length,?_⟩
  intro i h
  refine ⟨?_,r i h⟩
  have d := (rank a b (width+2*length+i)).1
  unfold time lag
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace
