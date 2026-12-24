import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingFlux

/-! The old destination on the second hit is the base
value. On the next first hit it is its complement. Both
equalities are independent of the initial destination. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing

def net (x : Bool) : Nat → Bool
  | 0 => false
  | k+1 => delta.testBit (lane x k) ^^ net x k

theorem shifts (x : Bool) :
    localMask.testBit (lane x 0)=x ∧
    (localMask.testBit (lane x 1) ^^ net x 1)=false ∧
    net x 32=(!x) := by cases x <;> decide +kernel

variable {z : Row} {x : Bool}

theorem addLane (x : Bool) (n k : Nat) : lane x (32*n+k)=lane x k := by
  unfold lane;rw [show (32*n+k)%32=k%32 by omega]

theorem block (h : Loaded z x) (n k : Nat) :
    raw z (32*n+k)=(net x k ^^ raw z (32*n)) := by
  induction k with
  | zero => rw [Nat.add_zero,net,Bool.false_xor]
  | succ k ih =>
    rw [←Nat.add_assoc,update h,addLane,ih,net,Bool.xor_assoc]

theorem firstValue (h : Loaded z x) (n : Nat) : old z (on n)=(x ^^ raw z (32*n)) := by
  have g := addLane x n 0
  rw [Nat.add_zero] at g
  rw [on,value h,g,(shifts x).1]

theorem secondValue (h : Loaded z x) (n : Nat) : old z (off n)=raw z (32*n) := by
  rw [off,value h,addLane,block h,←Bool.xor_assoc,(shifts x).2.1,Bool.false_xor]

theorem nextValue (h : Loaded z x) (n : Nat) : old z (on (n+1))=(!raw z (32*n)) := by
  rw [firstValue h,Nat.mul_succ,block h,(shifts x).2.2]
  cases x <;> cases raw z (32*n) <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
