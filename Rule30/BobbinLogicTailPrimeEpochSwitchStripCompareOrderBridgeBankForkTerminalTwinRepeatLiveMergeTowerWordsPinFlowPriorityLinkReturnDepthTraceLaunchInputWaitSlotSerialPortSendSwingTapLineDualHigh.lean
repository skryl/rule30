import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualWritten

/-! Start directly at the XOR with the two operands literal
and independent. The answer occupies the same ray four ticks
later and again after 8,388,608 ticks. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual

structure High (z : Row) (u v : Bool) : Prop where
  ready : Line.Ready Gap.source 2 z
  arg : z (-55)=u
  old : z (-56)=v

variable {z : Row} {u v : Bool}

theorem starts (g : Gap.Mode z u) :
    High (advance z 2) u ((!u) ^^ z (-56)) := by
  have f := Gap.available Gap.prepared (Gap.upper g) 0
  rw [level] at f
  exact ⟨f,(half g).1,(half g).2⟩

variable (g : High z u v)
include g

theorem matchBase : Match z (advance (base u) 2) (-56) := by
  intro i l
  by_cases q : i= -55
  · rw [q,g.arg,(read u).1]
  apply both g.ready (starts (mode u)).ready
  rw [Gap.levelTwo];unfold atDepth;omega

theorem launch :
    Has z 6 ∧ written z 6=(v ^^ u) := by
  have h := atLevel Gap.prepared g.ready
  have w := Line.write Gap.prepared g.ready
  rw [Gap.levelTwo] at h w
  rw [show payload z 6=u from g.arg,show target z 6=v from g.old] at w
  exact ⟨h,w⟩

theorem enters :
    Gap.Mode (advance z 2) u ∧ advance z 2 (-56)=written z 6 := by
  have p : Match (advance z 2) (advance (base u) 3) (-56) := by
    have q : advance (base u) 3=advance (advance (base u) 2) 2 := (Line.add _ 2).symm
    rw [q]
    exact carried (matchBase g) _
  have a := (full (mode u)).1
  refine ⟨⟨fun i l => (p i (by omega)).trans (a.1 i l),(p _ (by decide)).trans a.2⟩,?_⟩
  have r := edge (matchBase g) (block 2)
  change advance z 2 (-56)=(advance (advance (base u) 2) 2 (-56) ^^
    (z (-56) ^^ advance (base u) 2 (-56))) at r
  rw [Line.add,(read u).2.2.2,(read u).2.1,g.old] at r
  rw [r,(launch g).2]
  cases u <;> cases v <;> rfl

theorem cycle : High (advance z 3) u (!v) := by
  have h := starts (enters g).1
  rw [Line.add,(enters g).2,(launch g).2,show ((!u) ^^ (v ^^ u))=(!v) by
    cases u <;> cases v <;> rfl] at h
  exact h

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual
