import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendAddress

/-! Use the freshly changed target as a control on the very
next tick, and consume that update in another toggle. All
operands after the target are literal initial data. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
open Use (cell localStep)

def operand (w : Row) (i p j : Nat) := w (atDepth (target i p+j))

structure Steps (w : Row) (p d : Nat) (r u x y z : Bool) : Prop where
  control : cell w p d=r
  inputs : Use.Carry.Has w p d u x y z
  next : cell w (p+1) (d+2)=(x ^^ (u || r))
  write : cell w (p+2) (d+4)=(z ^^ ((u || r) && (x == y)))
  linked : cell w (p+2) (d+4)=(z ^^ ((x ^^ cell w (p+1) (d+2)) && (x == y)))

variable {w : Row} {i s p n : Nat}

theorem firstWrite (v : Delivered w i s p n) (l : 2≤n) :
    cell (state w i s) (p+1) (target i p+2)=
      (operand w i p 2 ^^ (operand w i p 1 || result w i s p)) := by
  rw [localStep,v.kept 2 (by decide) l,v.kept 1 (by decide) (by omega),v.toggled]
  rfl

theorem steps (v : Delivered w i s p n) (l : 4≤n) :
    Steps (state w i s) p (target i p) (result w i s p)
      (operand w i p 1) (operand w i p 2) (operand w i p 3) (operand w i p 4) := by
  have g : Use.Carry.Has (state w i s) p (target i p)
      (operand w i p 1) (operand w i p 2) (operand w i p 3) (operand w i p 4) :=
    ⟨v.kept 1 (by decide) (by omega),v.kept 2 (by decide) (by omega),
      v.kept 3 (by decide) (by omega),v.kept 4 (by decide) l⟩
  have a := operation g
  rw [v.toggled] at a
  have q := firstWrite v (by omega)
  refine ⟨v.toggled,g,q,a,?_⟩
  rw [q,a,Use.Carry.gate]
  simp

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
