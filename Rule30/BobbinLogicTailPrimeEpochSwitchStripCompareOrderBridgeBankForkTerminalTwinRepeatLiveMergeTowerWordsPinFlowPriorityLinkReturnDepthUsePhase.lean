import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRead

/-! The generated data alternates at successive reads.
The old target X has the same value at every one of those
reads, so both hold and flip are used on a common old bit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use

def output (z : Row) (n : Nat) := observe z 8192 (2*n+1) 5 (-24)

variable {z : Row} {u x y : Bool} (h : Entry z false u x y)
include h

theorem even (n : Nat) :
    view z (2*n) 7=false ∧ view z (2*n) 8=flip u n ∧ view z (2*n) 9=flip x n := by
  induction n with
  | zero =>
    obtain ⟨p,q,r,_⟩ := pins h
    simp [view,epoch,Bridge.zero,p,q,r,flip]
  | succ n ih =>
    obtain ⟨m,c,d⟩ := ih
    obtain ⟨a,b,e,_⟩ := stepAt h (2*n)
    obtain ⟨p,q,r,_⟩ := stepAt h (2*n+1)
    rw [show 2*(n+1)=2*n+1+1 by omega,p,q,r,a,b,e,m,c,d,advanceFlip,advanceFlip]
    cases flip u n <;> cases flip x n <;> decide

theorem odd (n : Nat) :
    view z (2*n+1) 7=true ∧ view z (2*n+1) 8=flip u (n+1) ∧ view z (2*n+1) 9=(x ^^ u) := by
  obtain ⟨m,c,d⟩ := even h n
  obtain ⟨a,b,e,_⟩ := stepAt h (2*n)
  rw [a,b,e,m,c,d,advanceFlip]
  unfold flip
  cases x <;> cases u <;> cases decide (n%2=1) <;> decide

theorem gate (n : Nat) :
    let p := 2*n+1
    (∀t : Nat,t<4 → monitor z 8192 p t=true) ∧
    observe z 8192 p 4 (-26)=flip u (n+1) ∧
    observe z 8192 p 4 (-25)=false ∧ observe z 8192 p 4 (-24)=false ∧
    output z n=flip u (n+1) := by
  have a := installed h (2*n+1)
  obtain ⟨m,c,_⟩ := odd h n
  rw [m,c] at a
  dsimp only [output]
  simp only [monitorAt,site]
  exact receive a

theorem alternate (n : Nat) : output z (n+1)=(!output z n) := by
  rw [(gate h (n+1)).2.2.2.2,(gate h n).2.2.2.2,advanceFlip]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use
