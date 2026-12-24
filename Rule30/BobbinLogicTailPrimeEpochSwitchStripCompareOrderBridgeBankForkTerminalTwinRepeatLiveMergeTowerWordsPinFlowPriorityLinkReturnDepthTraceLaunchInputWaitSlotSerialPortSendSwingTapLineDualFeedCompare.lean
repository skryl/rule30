import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFeedReturn

/-! Two finite preparations differ only at depth eight.
Whether the difference reaches every destination or none
from step zero onward depends on two independent later bits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Feed

theorem changes (e x y : Bool) (i : Nat) :
    out (!e) x y i=(out e x y i ^^ (x && y)) := by
  induction i with
  | zero => cases e <;> cases x <;> cases y <;> rfl
  | succ i ih =>
    rw [out,out,ih]
    exact (show ∀a x y : Bool,(y && !(a ^^ (x && y)))=((y && !a) ^^ (x && y))
      by decide) _ _ _

theorem endless (u e x y : Bool) (i : Nat) :
    answer (board u (!e) x y) i=(answer (board u e x y) i ^^ (x && y)) := by
  rw [value,value,changes]

theorem positive (u e x y : Bool) (m n i : Nat) (l : i≤m) :
    answer (visit (board u (!e) x y) m n) i=
      (answer (visit (board u e x y) m n) i ^^ (x && y)) := by
  rw [carry (matchAt u (!e) x y m n) i l,carry (matchAt u e x y m n) i l,changes]

theorem feedThrough (u e x y : Bool) (m n : Nat) :
    let z := board u e x y
    let t := count m n
    let w := written (sample z 2 t) 6
    let r := visit z m n
    Dual.Hit z t u (u ^^ e) ∧ w=e ∧ Run r w x y m ∧
      ∀i : Nat,i≤m → Port.Pipe.Same (memory r i) (fuel x y) (4*(m-i)) := by
  obtain ⟨a,b,g⟩ := live u e x y m n
  exact ⟨a,b,g,remained (matchAt u e x y m n)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Feed
