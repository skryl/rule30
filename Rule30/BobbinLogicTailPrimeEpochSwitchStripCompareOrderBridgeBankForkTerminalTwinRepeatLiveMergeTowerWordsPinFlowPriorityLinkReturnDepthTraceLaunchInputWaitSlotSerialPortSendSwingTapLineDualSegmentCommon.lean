import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentCode

/-! The first instruction affects only its local data and correction cells, even for an infinite word. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
open Port.Pipe (Packet)

def after (v : Port.Pipe.Stream) : Port.Pipe.Stream := fun i => v (24+i)

theorem advanceAfter (v : Port.Pipe.Stream) :
    Port.Pipe.step (after v)=after (Port.Pipe.step v) := by
  funext i
  simp only [Port.Pipe.step,Port.Pipe.head,after,Nat.add_assoc]

theorem determined {v w : Port.Pipe.Stream} (a : Port.Pipe.Same v w 8)
    (b : Port.Pipe.tail v 2=Port.Pipe.tail w 2) : v=w :=
  Port.Pipe.unique (Port.Pipe.aligned a _ (by decide))
    (Port.Pipe.unique (Port.Pipe.aligned (Port.Pipe.forward (n:=4) a) _ (by decide)) b)

theorem lastByte (p : Port.Pipe.Program) (i : Nat) (l : i<8) :
    after (codeOf p) i=(0x61 : Nat).testBit i := by
  rw [after,first p _ (by omega),raw,←Nat.testBit_shiftRight,(literal _).2.2]

variable {p q : Port.Pipe.Program} (g : ∀i : Nat,0<i → p i=q i)
include g

theorem common (j : Nat) (l : 2≤j) : expand p j=expand q j := by
  by_cases b : j<8
  · rw [expand,expand,show j%8=j by omega]
    have e : j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [expand,expand,g _ (by omega)]

theorem afterFour : Port.Pipe.tail (codeOf p) 2=Port.Pipe.tail (codeOf q) 2 := by
  rw [codeOf,codeOf,Port.Pipe.suffix,Port.Pipe.suffix]
  exact congrArg Port.Pipe.compile (funext fun i => common g _ (by omega))

theorem beyond : after (codeOf p)=after (codeOf q) := by
  apply determined
  · exact fun i l => (lastByte p i l).trans (lastByte q i l).symm
  change Port.Pipe.step (Port.Pipe.step (after (codeOf p)))=
    Port.Pipe.step (Port.Pipe.step (after (codeOf q)))
  rw [advanceAfter,advanceAfter,advanceAfter,advanceAfter]
  exact congrArg after (afterFour g)

theorem isolated (m i : Nat) (l : 24≤i) : finite p m i=finite q m i := by
  by_cases a : i<32*m
  · rw [limit p m _ a,limit q m _ a]
    have h := congrFun (beyond g) (i-24)
    rw [after,after,show 24+(i-24)=i by omega] at h
    exact h
  rw [outside _ _ _ (by omega),outside _ _ _ (by omega)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
