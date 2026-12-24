import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekClear

/-! One tick after the XOR, a literal writable cell is
updated by that answer OR another independent literal.
Two ticks suffice to enable an equality-controlled write. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek
open Use (cell localStep)

def data (z : Row) (d i : Nat) := z (atDepth (start d+i))

variable {z : Row} {d : Nat} (g : Has z d) (b : z (-48)=true)
include g

theorem intact {m : Nat} (w : rate m ∣ delay d) (i : Nat) (l : 0<i) (u : i≤m) :
    cell z (delay d) (start d+i)=data z d i :=
  restored g w _ (by omega) (by omega)

theorem ready (w : 32 ∣ delay d) :
    Use.Carry.Has z (delay d) (start d) (data z d 1) (data z d 2)
      (data z d 3) (data z d 4) := by
  have r : rate 4 ∣ delay d := w
  constructor <;> exact intact g r _ (by decide) (by decide)

include b

theorem answer : cell z (delay d) (start d)=(target z d ^^ payload z d) := Tap.xor g b

omit b in
theorem update (w : 8 ∣ delay d) :
    cell z (delay d+1) (start d+2)=(data z d 2 ^^ (data z d 1 || written z d)) := by
  have r : rate 2 ∣ delay d := w
  rw [localStep,intact g r 2 (by decide) (by decide),intact g r 1 (by decide) (by decide)]
  rfl

theorem command (w : 32 ∣ delay d) :
    cell z (delay d+2) (start d+4)=
      (data z d 4 ^^ Use.Carry.gate (data z d 1 || (target z d ^^ payload z d))
        (data z d 2) (data z d 3)) := by
  rw [Port.operation (ready g w),answer g b]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek
