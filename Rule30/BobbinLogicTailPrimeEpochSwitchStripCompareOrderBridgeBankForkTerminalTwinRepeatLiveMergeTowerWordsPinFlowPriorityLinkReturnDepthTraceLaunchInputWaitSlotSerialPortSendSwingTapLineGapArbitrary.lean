import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapRoute

/-! Independent data enter the remote operation without
changing the alternative gate's operands at any time.
The two preparations differ only at the one mode cell. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap

theorem farSide {a : Row} {k : Nat} (f : Free source (3+k) a) (l : 0<k) :
    Match (raise a) high (-58) := by
  have q := distant k
  intro j u
  by_cases e : j= -55
  · subst j;exact (modes f).2.2.trans highMode.2.symm
  rw [other a j e,single j e]
  exact f j (by unfold atDepth;omega)

theorem nearby {a : Row} {k : Nat} (f : Free source (3+k) a) (l : 0<k)
    (n t : Nat) :
    Match (Bridge.east (atVisit (raise a) k n) t)
          (Bridge.east (atVisit high k n) t) (-58) := by
  rw [atVisit,atVisit,date,date,sample,sample,turn,turn]
  exact carried (carried (farSide f l) _) _

theorem finite {a : Row} (s : Stops a) : Stops (raise a) := by
  obtain ⟨m,g⟩ := s
  refine ⟨m+30,?_⟩
  intro j l
  rw [other _ _ (by unfold atDepth at *;omega)]
  exact g _ (by unfold atDepth at *;omega)

theorem independent (k n : Nat) (l : 0<k) (c w v : Bool) :
    ∃a : Row,Family source (3+k) a ∧ Stops a ∧ Stops (raise a) ∧
      ∀m : Nat,
        let t := n+8*m
        let d := depth source (3+k)
        Read (atVisit a k t) d ∧ Read (atVisit (raise a) k t) 7 ∧
        Data (atVisit a k t) (3+k) d c w v ∧
        (∀s : Nat,Match (Bridge.east (atVisit (raise a) k t) s)
                        (Bridge.east (atVisit high k t) s) (-58)) := by
  obtain ⟨a,g,b,r⟩ := recurrent prepared (3+k) n c w v
  have f := free g
  refine ⟨a,g,b,finite b,?_⟩
  intro m
  obtain ⟨u,x⟩ := readAt f (n+8*m)
  refine ⟨u,x,?_,nearby f l _⟩
  dsimp only
  rw [atVisit,date]
  exact (r m).2

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
