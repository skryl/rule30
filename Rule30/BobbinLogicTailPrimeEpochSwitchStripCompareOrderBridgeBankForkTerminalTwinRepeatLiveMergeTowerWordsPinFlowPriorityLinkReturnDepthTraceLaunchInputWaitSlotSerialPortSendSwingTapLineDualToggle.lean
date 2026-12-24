import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualHistory
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanThird

/-! Both launch pins may vary. The first equals the first
operand. Together they determine the second operand bijectively.
The second launch pin toggles once per full interval. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual
set_option exponentiation.threshold 80000

def base (u : Bool) := if u then Gap.high else Gap.source

theorem mode (u : Bool) : Gap.Mode (base u) u := by
  cases u
  · exact Gap.baseMode
  exact Gap.highMode

theorem pin (u : Bool) : base u (-56)=false := by
  cases u
  · exact Gap.prepared.blank (-56) (by decide)
  exact (Gap.single (-56) (by decide)).trans (Gap.prepared.blank (-56) (by decide))

set_option maxHeartbeats 5000000 in
theorem read (u : Bool) :
    advance (base u) 2 (-55)=u ∧ advance (base u) 2 (-56)=(!u) ∧
    advance (base u) 3 (-55)=u ∧ advance (base u) 3 (-56)=true := by
  cases u
  · exact ⟨(Gap.bit 512 1 (by decide)).trans (by decide +kernel),
      (Gap.bit 512 0 (by decide)).trans (by decide +kernel),
      (Gap.last 1).trans (by decide +kernel),(Gap.last 0).trans (by decide +kernel)⟩
  exact ⟨(mid 1).trans (by decide +kernel),(mid 0).trans (by decide +kernel),
    (last 1).trans (by decide +kernel),(last 0).trans (by decide +kernel)⟩

variable {z : Row} {u : Bool} (g : Gap.Mode z u)
include g

theorem aligned : Match z (base u) (-56) := by
  intro i l
  by_cases q : i= -55
  · rw [q,g.2,(mode u).2]
  exact (g.1 i (by omega)).trans ((mode u).1 i (by omega)).symm

theorem half :
    advance z 2 (-55)=u ∧ advance z 2 (-56)=((!u) ^^ z (-56)) := by
  obtain ⟨p,q,_⟩ := read u
  rw [advance] at p q
  rw [advance,carried (aligned g) _ _ (by decide),edge (aligned g),p,q,pin,Bool.xor_false]
  exact ⟨rfl,rfl⟩

theorem full : Gap.Mode (advance z 3) u ∧ advance z 3 (-56)=(!z (-56)) := by
  obtain ⟨_,_,p,q⟩ := read u
  rw [advance] at p q
  refine ⟨⟨?_,(carried (aligned g) _ _ (by decide)).trans p⟩,?_⟩
  · have h := (record Gap.prepared.active Gap.prepared.blank 3).still
    rw [Gap.levelThree] at h
    exact fun i l => (carried g.1 _ i l).trans (h i (by unfold atDepth;omega))
  rw [advance,edge (aligned g),q,pin];simp

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual
