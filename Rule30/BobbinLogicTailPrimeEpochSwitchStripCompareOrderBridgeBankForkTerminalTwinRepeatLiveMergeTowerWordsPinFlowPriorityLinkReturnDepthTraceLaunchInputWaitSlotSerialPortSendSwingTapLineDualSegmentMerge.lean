import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentLiteral

/-! After four ticks the entire remaining half-row is common across all choices of the first record. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
open Port.Pipe (Packet)

theorem initial (p : Port.Pipe.Program) {m : Nat} (l : 0<m) :
    Port.Pipe.Same (finite p m) (raw (p 0)) 32 :=
  fun i u => (limit p m i (by omega)).trans (first p i u)

theorem topBits (p : Port.Pipe.Program) {m : Nat} (l : 0<m) :
    Port.Pipe.Same (Port.Pipe.tail (finite p m) 2) (Port.Pipe.tail (codeOf p) 2) 24 := by
  have f : Port.Pipe.Same (finite p m) (codeOf p) 32 :=
    fun i u => limit p m i (by omega)
  exact Port.Pipe.forward (n:=24) (Port.Pipe.forward (n:=28) f)

theorem outsideTail {v w : Port.Pipe.Stream} (h : after v=after w) :
    after (Port.Pipe.tail v 2)=after (Port.Pipe.tail w 2) := by
  change after (Port.Pipe.step (Port.Pipe.step v))=after (Port.Pipe.step (Port.Pipe.step w))
  rw [←advanceAfter,←advanceAfter,←advanceAfter,←advanceAfter,h]

variable {p q : Port.Pipe.Program} (g : ∀i : Nat,0<i → p i=q i)
include g

theorem merged (m : Nat) :
    Port.Pipe.tail (finite p m) 2=Port.Pipe.tail (finite q m) 2 := by
  by_cases l : 0<m
  · funext i
    by_cases a : i<24
    · rw [topBits p l _ a,topBits q l _ a,afterFour g]
    have s : after (finite p m)=after (finite q m) :=
      funext fun j => isolated g m (24+j) (by omega)
    have f := congrFun (outsideTail s) (i-24)
    rw [after,after,show 24+(i-24)=i by omega] at f
    exact f
  rw [show finite p m=finite q m from funext fun i =>
    (outside _ _ _ (by omega)).trans (outside _ _ _ (by omega)).symm]

theorem allLater (m i : Nat) (l : 2≤i) :
    Port.Pipe.tail (finite p m) i=Port.Pipe.tail (finite q m) i := by
  rw [show i=2+(i-2) by omega,←Port.Pipe.tailAdd,←Port.Pipe.tailAdd,merged g]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
