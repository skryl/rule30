import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayHistory

/-! The low fourteen bits come from the same nine-ray
controller as before. Bits fourteen through twenty-four come
from the distant marker and its ten following literal cells. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
set_option maxRecDepth 4096

def reverse (w : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => 2*reverse w i + (w.testBit i).toNat

def packed (e x y c a : Bool) :=
  header e true+16384*reverse (Return.travel (stamp x y c a) 504) 11

theorem lower : ∀e x y c a : Bool,∀i : Fin 14,
    (Wire.code e true false false false false).testBit i.val=(packed e x y c a).testBit i.val := by decide +kernel

theorem upper : ∀e x y c a : Bool,∀i : Fin 11,
    (Return.travel (stamp x y c a) 504).testBit (10-i.val)=
      (packed e x y c a).testBit (14+i.val) := by decide +kernel

theorem table : ∀e x y c a : Bool,
    (Wire.advance (packed e x y c a) 8).testBit 8=select e x y c a := by decide +kernel

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
