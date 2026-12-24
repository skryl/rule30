import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorCarry

/-! One fixed autonomous run realizes the iteration of
the two-hit map. In particular, both supplied control bits
can affect a subsequent write to a third, independent bit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor

def history (w k b : Bool) : Nat → Bits
  | 0 => ⟨false,w,k,b⟩
  | n+1 => twice (history w k b n)

theorem low (w k b : Bool) (n : Nat) : (history w k b n).r=false := by
  cases n <;> rfl

theorem sequence (w k b : Bool) (n : Nat) :
    initialState (preset w k b) (on n)=history w k b n := by
  induction n with
  | zero => exact beginAt w k b
  | succ n ih =>
    have h := prepare w k b
    obtain ⟨a,c⟩ := pairs h n
    rw [update h c,update h a,ih,cycle _ (low _ _ _ _)]
    rfl

theorem run (w k b : Bool) (n : Nat) :
    let z := preset w k b
    let a := history w k b n
    let key := (finalState z (on n)).k
    key=(a.k ^^ !a.w) ∧
    (initialState z (off n)).k=key ∧ (interim z (off n)).k=key ∧
    (finalState z (on n)).b=a.b ∧
    (initialState z (on (n+1))).b=(a.b ^^ !key) ∧
    initialState z (on (n+1))=twice a := by
  have h := prepare w k b
  obtain ⟨u,v⟩ := pairs h n
  have q := readback h u v (by rw [sequence,low])
  rw [sequence w k b n] at q
  exact q

theorem transmitted (w k b : Bool) :
    let z := preset w k b
    (finalState z (on 0)).k=(k ^^ !w) ∧
    (interim z (off 0)).k=(k ^^ !w) ∧
    (finalState z (off 0)).b=(b ^^ (k ^^ w)) ∧
    (initialState z (on 1)).b=(b ^^ (k ^^ w)) := by
  obtain ⟨p,_,q,_,_,r⟩ := run w k b 0
  have e := (transition (prepare w k b) (pairs (prepare w k b) 0).2).2.2
  have g := congrArg Bits.b r
  rw [e] at r
  have f := congrArg Bits.b r
  simp only [restart,twice,history] at f g
  exact ⟨p,q.trans p,f,g⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor
