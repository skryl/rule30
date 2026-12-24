import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapVisible

/-! Turn on one extra literal pin, at depth seven.
The previous 1024-lane calculation changes in just two
columns. Recheck every lane by ordinary kernel reduction. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual
open Gap (roll lane marks)

def pulse : Nat := 0x7cc8127100804100f60adf7f0fa9b04bbd90fc7628ffbce2459efb5054d0dcf73e0da6b1dec50aed898e30fa4823db107b898ea95f3a424072c92c62541fb5eb8337ed8eff7fbeff09f52080f0564fb4426f0389d700431dba6104afab2f2308c1f2594e213af5127671cf05b7dc24ef84767156a0c5bdbf8d36d39dabe04a14

def matrix := Gap.matrix ^^^ (Gap.stack [pulse,2^1024-1])

def raw : Nat := 0x1d3784d90e5d639902

def repair : List Nat := 1::Gap.correction.tail

def finish := (matrix >>> 1) ^^^ marks repair

set_option exponentiation.threshold 80000

set_option maxHeartbeats 300000000 in
theorem checked : roll matrix 16384=finish := by decide +kernel

theorem link (r i : Nat) (l : r+1<1024) :
    finish.testBit (1024*i+r)=matrix.testBit (1024*i+(r+1)) := by
  rw [finish,Nat.testBit_xor,Gap.absent _ _ _ l,Bool.xor_false,Nat.testBit_shiftRight,
    show 1+(1024*i+r)=1024*i+(r+1) by omega]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual
