import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingGate

/-! Extend the preceding calculation to one independent
memory cell. A zero on ray 20 suffices to calculate the
translation of either starting value on that ray. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
open Plan.Packed (ones ones_bit)

def extended := first <<< 64

def delta := 0x7c0b737817da6cab

def localMask := 0x20888460176e01fe

set_option maxHeartbeats 30000000 in
theorem cycle : weave extended 16384 &&& ones 64=delta := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem short : weave extended 366 &&& ones 64=localMask := by decide +kernel

theorem small (x : Bool) (m : Nat) : lane x m<64 := by
  unfold lane;cases x <;> simp <;> omega

theorem column {u t : Nat} (g : weave extended t &&& ones 64=u) (x : Bool) (m : Nat) :
    (weave extended t).testBit (lane x m)=u.testBit (lane x m) := by
  rw [←g,Nat.testBit_and,ones_bit,decide_eq_true (small x m),Bool.and_true]

theorem leading {x : Bool} {m a : Nat} (e : Lane (lane x m) first a) :
    Lane (lane x m) extended (a <<< 1) := by
  intro i
  rw [extended,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  cases i with
  | zero => simp [Nat.not_le_of_lt (small x m)]
  | succ n =>
    simp only [decide_eq_true (show 64≤64*(n+1)+lane x m by omega),
      decide_eq_true (show 1≤n+1 by omega),Bool.true_and,
      show 64*(n+1)+lane x m-64=64*n+lane x m by omega,Nat.add_sub_cancel]
    exact e n

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
