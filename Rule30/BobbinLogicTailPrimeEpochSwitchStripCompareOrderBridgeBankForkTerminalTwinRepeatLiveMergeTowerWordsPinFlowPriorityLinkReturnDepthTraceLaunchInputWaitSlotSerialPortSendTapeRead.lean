import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTapeBoot

/-! At every split of a single tape, the generated control
and all later stations are simultaneously available. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
open Marker (Op)

structure Active (x : Row) (i s p t : Nat) (c : Bool) (ys : List Op) : Prop where
  suffix : Marker.Ready (view x i s p t) c ys
  control : Marker.Marked (view x i s p t) c
  unread : ∀j,4≤j → j<Marker.width ys.length →
    view x i s p t j=x (atDepth (target i p+(2*t+j)))

variable {x : Row} {i p s t : Nat} {c : Bool} {xs ys : List Op}

theorem consume (a : Boot x i s p c (xs++ys)) :
    Active x i s p (Marker.cost xs.length ys.length) (Marker.compute c xs) ys := by
  obtain ⟨g,h,f⟩ := Tape.split a.initial
  refine ⟨g,h,?_⟩
  intro j lo hi
  have u : 2*Marker.cost xs.length ys.length+j<Marker.width (xs++ys).length := by
    rw [List.length_append,← Marker.size];omega
  exact (f j lo hi).trans (by
    simpa only [view,scan,Nat.mul_zero,Nat.add_zero] using a.kept _ (by omega) u)

theorem answer (a : Boot x i s p c xs) :
    Use.cell (state x i s) (p+Marker.cost xs.length 0)
      (target i p+2*Marker.cost xs.length 0)=Marker.compute c xs := by
  have b := consume (xs:=xs) (ys:=[]) (show Boot x i s p c (xs++[]) by simpa using a)
  simpa only [view,scan,List.length_nil,Nat.add_zero] using b.control.1

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
