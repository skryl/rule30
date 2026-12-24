import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingDelay

/-! The actual comparison computed in the preceding odd
epoch is the live control cell. There is no polarity change
for this rank. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing

theorem plain : polarity (period 0) 7=false := by
  have a : comparison (entry seed (2*0+1)) 7=true :=
    (generated 0).2.1.trans ((Use.gate Use.original 0).2.2.2.2.trans (by decide))
  have b : Mark (entry seed (2^1)) 8 := by rw [←Slot.eight];exact power 1
  rw [polarity,show period 0+period 0=8192*2^1 by decide,show period 0=8192*(2*0+1) by decide]
  unfold entry epoch at a b
  rw [a,b.one];rfl

variable {z : Row} {x : Bool} {m : Nat}

theorem table (x : Bool) (m : Nat) :
    first.testBit (64*11+lane x m)=signal m ∧
    data x m 8=signal m ∧
    matchWord (data x m)=decide (m%32<2) := by
  have g := flags x ⟨m%32,by omega⟩
  simp only [signal,matchWord,data,lane,Nat.mod_mod,
    show m%32%2=m%2 by omega] at g
  exact g

theorem controls (h : Loaded z x) (m : Nat) :
    entry z (2*m) (atDepth 8)=signal m ∧
    Use.cell (entry z (2*m)) 362 8=signal m := by
  have a := read h m 0 8 (by decide)
  rw [Use.cell,Bridge.zero] at a
  exact ⟨a.trans (table x m).1,
    (delayed h m 8 (by decide) (by decide)).trans (table x m).2.1⟩

theorem earlier (h : Loaded z x) (l : 0<m) :
    Mark (entry z (2*m-1)) 7 ∧
    comparison (entry z (2*m-1)) 7=signal m := by
  have b := clock h
  have g : Mark (entry z (2*m-1)) (rankDepth 0) := by
    rw [show 2*m-1=2^0*(2*(m-1)+1) by omega]
    exact rankAt b (by rw [seven];exact blank h) _
  have f : entry z (2*m-1+2^0) (atDepth (rankDepth 0+1))=
      (comparison (entry z (2*m-1)) (rankDepth 0) ^^ polarity (period 0) (rankDepth 0)) := by
    rw [Input.add]
    exact transfer (returnAt b _) g (rank false false 0).2.2
  rw [seven,plain,Bool.xor_false,show 2*m-1+2^0=2*m by omega] at f
  rw [seven] at g
  exact ⟨g,f.symm.trans (controls h m).1⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
