import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTapeSequence

/-! Two rows, with two different packet inputs, each have
32 consecutive even launch words. Each spatial column of
the certificate contains those 64 bits in interleaved order. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
set_option exponentiation.threshold 4000

def high :=
  Return.block 19 ||| Return.block 20 ||| Return.block 28 ||| Return.block 36 |||
  Return.block 43 ||| Return.block 44 ||| Return.block 47 ||| Return.block 49 |||
  Return.block 50 ||| Return.block 53 ||| Return.block 54 ||| Return.block 55 |||
  Return.block 56 ||| Return.block 57

def first := high |||
  0x333333333333333333333333333333330f0f0f0f0f0f0f0ffcfcfcfcfcfcfcfc3cc33cc33cc33cc3c3f0c3f0c3f0c3f0c0f33f0cc0f33f0c99699a5a99699a5a5b193d7c5b193d7c85f7415e2f5debf495189e49e26fe31684f797e66f511249

def next := high |||
  0xccccccccccccccccccccccccccccccccc3c3c3c3c3c3c3c33f3f3f3f3f3f3f3fcf30cf30cf30cf3030fc30fc30fc30fc303ccfc3303ccfc3a65a6696a65a669616c64f5f16c64f5f217dd0578bd77afda5462792789bf8c5613de5f99bd44492

theorem fits : first<2^(64*58) ∧ next<2^(64*58) := by decide +kernel

set_option maxHeartbeats 30000000 in
theorem turn : weave first 16384=next := by decide +kernel

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
