import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFeed

/-! The unbounded stream behind the moving answer has an
eight-cell code. Its next two-tick transition retains that
code while updating the incoming answer. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Feed

def state (b x y : Bool) := b.toNat+2*code x y

def out (e x y : Bool) : Nat → Bool
  | 0 => bit e x y
  | i+1 => y && !(out e x y i)

theorem initial : ∀e x y : Bool,
    Seek.Wire.advance (raw e x y) 6=state (bit e x y) x y := by decide +kernel

theorem two : ∀b x y : Bool,
    Seek.Wire.advance (state b x y) 2=state (y && !b) x y := by decide +kernel

theorem gate : ∀b x y : Bool,
    Port.Pipe.apply b (packet x y)=(y && !b) := by decide

theorem first : ∀x y : Bool,Port.Pipe.head (fuel x y) 0=packet x y := by decide

theorem low : ∀b x y : Bool,(state b x y).testBit 0=b := by decide

theorem upper (b x y : Bool) (j : Nat) :
    (state b x y).testBit (j+1)=fuel x y j := by
  have a : ∀b x y : Bool,state b x y >>> 1=code x y := by decide
  rw [fuel,←a b x y,Nat.testBit_shiftRight,Nat.add_comm]

theorem history (e x y : Bool) (i : Nat) :
    Seek.Wire.advance (raw e x y) (6+2*i)=state (out e x y i) x y := by
  induction i with
  | zero => exact initial _ _ _
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    change Seek.Wire.advance (Seek.Wire.advance (raw e x y) (6+2*i)) 2=_
    rw [ih,two,out]

theorem even (e x y : Bool) (i : Nat) :
    out e x y (2*i)=bit e x y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,out,out,ih]
    cases e <;> cases x <;> cases y <;> rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Feed
