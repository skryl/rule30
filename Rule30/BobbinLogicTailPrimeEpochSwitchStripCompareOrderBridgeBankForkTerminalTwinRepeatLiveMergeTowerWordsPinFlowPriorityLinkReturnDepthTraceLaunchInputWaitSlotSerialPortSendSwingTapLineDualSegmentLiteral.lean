import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentPhysical

/-! The four-tick answer precedes any influence from correction bits or from later instructions. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
open Port.Pipe (Packet)

open Use (cell)

theorem adjusted {v : Port.Pipe.Stream} {r : Packet}
    (a : Port.Pipe.head v 0=idle) (b : Port.Pipe.head v 4=r) :
    Port.Pipe.head (Port.Pipe.step v) 0=adjust r := by
  have h0 : v 0=false := congrArg Packet.u a
  have h1 : v 1=false := congrArg Packet.x a
  have h2 : v 2=false := congrArg Packet.y a
  have h3 : v 3=false := congrArg Packet.z a
  rw [←b]
  simp [Port.Pipe.head,Port.Pipe.step,Port.Pipe.mask,adjust,Use.Carry.gate,h0,h1,h2,h3]

theorem fourTicks {z : Row} {t d : Nat} {r : Packet}
    (a : Port.Pipe.head (Port.Pipe.tape z t d) 0=idle)
    (b : Port.Pipe.head (Port.Pipe.tape z t d) 4=r) :
    cell z (t+4) (d+8)=update (cell z t d) r := by
  rw [show t+4=t+2+2 by omega,show d+8=d+4+4 by omega,
    Port.Pipe.gate,Port.Pipe.gate,Port.Pipe.move,adjusted a b,a]
  exact (logical _ _).1

theorem sites (z : Row) (t d n : Nat) :
    carry z t d n=Rule30.run z (t+16*n) (↑t+atDepth d-16*↑n) ∧
    earlyValue z t d n=Rule30.run z (t+16*n+4) (↑t+atDepth d-16*↑n-4) := by
  rw [carry,earlyValue,Port.Pipe.location,Port.Pipe.location,
    show t+2*(8*n)=t+16*n by omega,
    show t+2*(8*n+2)=t+16*n+4 by omega,
    show ↑t+atDepth d-2*↑(8*n:Nat)=↑t+atDepth d-16*↑n by omega,
    show ↑t+atDepth d-2*↑(8*n+2:Nat)=↑t+atDepth d-16*↑n-4 by omega]
  exact ⟨rfl,rfl⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
