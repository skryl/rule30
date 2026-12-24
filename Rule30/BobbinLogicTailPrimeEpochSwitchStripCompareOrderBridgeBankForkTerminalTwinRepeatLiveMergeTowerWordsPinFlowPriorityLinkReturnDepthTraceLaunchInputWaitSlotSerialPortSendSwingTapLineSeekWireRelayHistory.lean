import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelay

/-! The final eight-tick interaction has a common western
input at every permitted distance. A 512-tick return of a
comparison row reduces the calculation to its first 504 ticks. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
open Carrier (ray)
open Use (cell)

variable {z : Row} {h : Nat} {e x y c a : Bool} (g : Ready z h e x y c a)
include g

theorem localView (i : Nat) :
    ray z (meet h) (-62-i)=cell (shadow (low z) (deep h)) (meet h) (22+deep h+i) := by
  have f : Carrier.Agree (-57) z (low z) :=
    fun j l => by rw [low,Use.Range.setBit,if_neg (by omega)]
  rw [f.after _ _ (by omega),←rayAt h i,←Use.Range.diagonal]
  have p : Has (low z) (deep h) := g.pair.far
  by_cases l : i=0
  · rw [l,Nat.add_zero,maintained p (waiting h),pin p]
  exact through p _ (Nat.le_of_lt (waiting h)) _ (by omega)

theorem history (i : Nat) (l : i≤10) :
    ray z (meet h) (-62-i)=(Return.travel (stamp x y c a) 504).testBit (10-i) := by
  have p : Has (low z) (deep h) := g.pair.far
  have f := scale (growth p 8) h
  rw [show rate 8=512 by decide] at f
  rw [localView g i,cell,early,←Bridge.add,carried f 504 _ (by unfold start atDepth;omega),
    show atDepth (22+deep h+i)=atDepth (place h)+↑(10-i:Nat) by
      unfold place start atDepth;omega]
  exact Return.flow g.frame 504 _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
