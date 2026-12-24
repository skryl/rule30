import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorSequence

/-! A fourth independently writable data cell. On every
pair of hits W selects which of K and B governs its write.
The selected operands and the selector are live records. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux
open Plan.Packed (ones ones_bit)

def extend (v : Bool) := (Nor.start ^^^ (if v then ones 128 else 0)) <<< 128

def mask (v : Bool) (t : Nat) := roll (extend v) t &&& ones 128

def readAt (v : Bool) :=
  if v then 0xc6e33c6f62449527e5e1499098b62519 else 0x5c8ee97cc31911127f8c9c8339eba12c

def writeAt (v : Bool) :=
  if v then 0x2883eae4361020387d856d11b7ba6fc2 else 0xdbce3d038f131cd48ec8baf60eb9532e

def delta (v : Bool) :=
  if v then 0xf3a4850f0d58cec76899bfffc68d56e0 else 0x26baa9c92eba504dbd879339e56fc86a

set_option maxHeartbeats 10000000 in
theorem openEq (v : Bool) : mask v 366=readAt v := by cases v <;> decide +kernel

set_option maxHeartbeats 70000000 in
theorem writeEq (v : Bool) : mask v 8942=writeAt v := by cases v <;> decide +kernel

set_option maxHeartbeats 100000000 in
theorem fullEq (v : Bool) : mask v 16384=delta v := by cases v <;> decide +kernel

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux
