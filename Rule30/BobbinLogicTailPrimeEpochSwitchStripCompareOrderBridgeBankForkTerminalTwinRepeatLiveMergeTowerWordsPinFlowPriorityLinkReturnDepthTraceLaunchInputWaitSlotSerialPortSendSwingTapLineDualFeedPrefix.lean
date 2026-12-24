import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFeedWord

/-! Finite prefix transport is valid through the last packet
regardless of the unspecified remainder of the physical row. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Feed

def Run (z : Row) (e x y : Bool) (m : Nat) :=
  (∀i : Nat,i≤m → answer z i=out e x y i) ∧
  (∀i : Nat,i<m → Port.Pipe.head (memory z i) 0=packet x y ∧
    answer z (i+1)=Port.Pipe.apply (answer z i) (packet x y) ∧
    answer z (i+1)=(y && !answer z i))

variable {z : Row} {u e x y : Bool} {m : Nat}
variable (g : Match z (board u e x y) (atDepth (43+4*m)))
include g

theorem carry (i : Nat) (l : i≤m) : answer z i=out e x y i := by
  rw [←value u e x y,answer,answer,Port.Pipe.carry,Port.Pipe.carry,Use.cell,Use.cell]
  exact carried g _ _ (by unfold atDepth;omega)

theorem remained (i : Nat) (l : i≤m) :
    Port.Pipe.Same (memory z i) (fuel x y) (4*(m-i)) := by
  intro j a
  rw [←supply u e x y i,memory,memory,Port.Pipe.memory,Port.Pipe.memory,
    Port.Pipe.tape,Port.Pipe.tape,Use.cell,Use.cell]
  exact carried g _ _ (by unfold atDepth;omega)

theorem run : Run z e x y m := by
  refine ⟨carry g,?_⟩
  intro i l
  have p := (Port.Pipe.aligned (remained g i (by omega)) 0 (by omega)).trans (first x y)
  have q := (Port.Pipe.update z 6 42 i).2
  rw [memory] at p
  rw [p] at q
  refine ⟨p,q,?_⟩
  rw [answer,q,gate]
  rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Feed
