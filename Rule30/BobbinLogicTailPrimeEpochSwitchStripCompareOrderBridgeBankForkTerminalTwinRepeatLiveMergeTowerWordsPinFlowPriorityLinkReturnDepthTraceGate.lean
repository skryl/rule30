import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceWords

/-! The observed choices are between holding and flipping
the actual previous value of one physical cell. At a new
rank the left input changes alone. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace

def date (a b : Bool) (n k : Nat) := 8192*n+time a b k

def position (a b : Bool) (n k : Nat) : Int :=
  ↑(8192*n:Nat)+site a b k-↑(time a b k)

theorem physical (a b : Bool) (n k : Nat) :
    digit a b n k=Rule30.run (program a b) (date a b n k) (position a b n k) := rfl

theorem before (a b : Bool) (n k : Nat) (i : Int) :
    previous a b n k i=Rule30.run (program a b) (date a b n k-1) (position a b n k+1-i) := by
  have l := positiveTime a b k
  rw [previous,sample,observe,date,position,
    show 8192*n+(time a b k-1)=8192*n+time a b k-1 by omega]
  congr 1
  omega

theorem localGate (a b : Bool) (n k : Nat) :
    digit a b n k=
      localRule (previous a b n k 2) (previous a b n k 1) (previous a b n k 0) := by
  have g : 0<date a b n k := by have h := positiveTime a b k;unfold date;omega
  rw [physical,before,before,before,show date a b n k=date a b n k-1+1 by omega,
    Rule30.run,Rule30.step]
  simp only [Nat.add_sub_cancel]
  congr 2 <;> omega

theorem physicalChoice (a b : Bool) (n k : Nat) :
    let s := date a b n k
    let j := position a b n k
    Rule30.run (program a b) s j=
      (Rule30.run (program a b) (s-1) j ^^ toggle a b n k) := by
  have h := before a b n k 1
  rw [show position a b n k+1-1=position a b n k by omega] at h
  dsimp only
  rw [← physical,← h,toggle]
  cases previous a b n k 1 <;> cases digit a b n k <;> decide

theorem exact (a b : Bool) (n k : Nat) :
    let m := n+2^k
    (∀t : Nat,t<time a b k → ∀j : Int, -26≤j → sample a b m t j=sample a b n t j) ∧
    previous a b m k 2=(!previous a b n k 2) ∧
    previous a b m k 1=previous a b n k 1 ∧
    previous a b m k 0=previous a b n k 0 ∧
    digit a b m k=(!digit a b n k) ∧ toggle a b m k=(!toggle a b n k) := by
  obtain ⟨l,g,r⟩ := changed a b n k
  exact ⟨fun t h j p => sameTrace a b n k t j h p,l,g,r,
    flipDigit a b n k,flipToggle a b n k⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace
