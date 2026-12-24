import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayPacked

/-! At the leading edge, a remote target is toggled only
when the arriving control and first operand are high and two
additional literal bits agree. The enable has no influence on
anything strictly beyond that target at the answer tick. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
open Carrier (ray)
open Use (cell)

variable {z : Row} {h : Nat} {e x y c a : Bool}

theorem beyond (z : Row) (h i : Nat) (l : 0<i) :
    cell z (moment h) (place h+i)=cell (low z) (moment h) (place h+i) := by
  have f : Carrier.Agree (-57) z (low z) :=
    fun j l => by rw [low,Use.Range.setBit,if_neg (by omega)]
  have b := leading h
  rw [Use.Range.diagonal,Use.Range.diagonal,f.after _ _ (by unfold atDepth at *;omega)]

variable (g : Ready z h e x y c a)
include g

theorem window (i : Nat) (u : i≤24) :
    ray z (meet h) (-48-i)=(packed e x y c a).testBit i := by
  by_cases q : i<14
  · have z := front g.pair (-48-i) (by omega) (by omega)
    rw [decide_eq_true (show 0<rank h by unfold rank;omega)] at z
    exact (z.trans (Wire.lower e true false false false false i q)).trans
      (lower e x y c a ⟨i,q⟩)
  rw [show (-48:Int)-i= -62-↑(i-14:Nat) by omega,history g _ (by omega)]
  have p := upper e x y c a ⟨i-14,by omega⟩
  dsimp only at p
  rwa [show 14+(i-14)=i by omega] at p

theorem remote : cell z (moment h) (place h)=select e x y c a := by
  rw [Use.Range.diagonal,leading]
  exact (valid (window g) 8 8 (by decide)).trans (table e x y c a)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
