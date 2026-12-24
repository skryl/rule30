import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapProjection

/-! The first three positive levels on this orbit exhibit
a unit gap followed by a two-site gap. Only the prefix
through relative depth eight is used. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap

def pattern (u m d : Nat) :=
  ∀j : Fin 9,0<j.val → j.val≤d → u.testBit (1024*(8-j.val)+m)=decide (j.val=d)

theorem solve (i d u m : Nat) (p : 0<d) (q : d≤8) (e : pattern u m d)
    (b : ∀j : Nat,Bridge.east source (block i) (-56+↑j)=u.testBit (1024*j+m)) :
    depth source i=d := by
  have g (j : Nat) (l : 0<j) (v : j≤d) :
      Bridge.east source (block i) (atDepth (22+j))=decide (j=d) := by
    rw [show atDepth (22+j)= -56+↑(8-j:Nat) by unfold atDepth;omega,b]
    exact e ⟨j,by omega⟩ l v
  apply distinct (bound prepared.active prepared.blank i).2
  refine ⟨p,?_,?_⟩
  · rw [g d p (Nat.le_refl _),decide_eq_true rfl]
  intro j l v
  rw [g j l (by omega),decide_eq_false (by omega)]

set_option exponentiation.threshold 80000
set_option maxHeartbeats 2000000

theorem levelOne : depth source 1=5 :=
  solve 1 5 matrix 256 (by decide) (by decide) (by unfold pattern;decide +kernel)
    (fun j => bit 256 j (by decide))

theorem levelTwo : depth source 2=6 :=
  solve 2 6 matrix 512 (by decide) (by decide) (by unfold pattern;decide +kernel)
    (fun j => bit 512 j (by decide))

theorem levelThree : depth source 3=8 :=
  solve 3 8 finish 1023 (by decide) (by decide) (by unfold pattern;decide +kernel) last

theorem adjacent : depth source (1+1)=depth source 1+1 := by
  rw [show 1+1=2 by rfl,levelTwo,levelOne]

theorem spaced : depth source (2+1)=depth source 2+2 := by
  rw [show 2+1=3 by rfl,levelThree,levelTwo]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
