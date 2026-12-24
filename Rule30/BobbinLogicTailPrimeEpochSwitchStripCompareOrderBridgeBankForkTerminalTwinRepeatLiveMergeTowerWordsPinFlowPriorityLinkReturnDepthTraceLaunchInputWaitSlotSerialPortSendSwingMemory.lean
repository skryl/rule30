import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNext

/-! One transition reads two physical bits R and W at
time t+4. A fresh R arrives on the next pass. The previous
write on ray 20 is its new operand W. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing

structure Step (z : Row) (t s : Nat) (x : Bool) : Prop where
  gap : t+6<s
  low : result z s=(x || !result z t)
  change : written z t=(old z t ^^ result z t)
  recall : old z s=written z t

variable {z : Row} {x : Bool} {t s : Nat}

theorem step (h : Loaded z x) (a : NextHit z t s) : Step z t s x := by
  obtain ⟨n,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := identify h a
  · refine ⟨by unfold on off instant;omega,?_,toggle (front h n),(toSecond h n).symm⟩
    rw [firstResult h,secondResult h];cases x <;> decide
  refine ⟨by unfold on off instant;omega,?_,toggle (back h n),(toFirst h n).symm⟩
  rw [firstResult h,secondResult h];cases x <;> decide

theorem compare (h : Loaded z x) (a : Fire z t) (l : 362<t) :
    ∃m : Nat,t=instant m ∧ 0<m ∧ Mark (entry z (2*m-1)) 7 ∧
      Armed z t x (comparison (entry z (2*m-1)) 7) := by
  obtain ⟨m,rfl,v⟩ := (valid h).mp a
  have p : 0<m := by unfold instant at l;omega
  exact ⟨m,rfl,p,actual h v p⟩

theorem netIdentity (h : Loaded z x) (a : NextHit z t s)
    (w : Row) (g : Match w (Bridge.east z (t+6)) (atDepth 20)) :
    Use.cell w (s+4-(t+6)) 20=w (atDepth 20) := by
  have r := step h a
  have q := r.gap
  have v := r.recall
  unfold old written Use.cell at v
  rw [Use.cell,edge g,Bridge.add,show t+6+(s+4-(t+6))=s+4 by omega,v]
  cases w (atDepth 20) <;> cases Bridge.east z (t+6) (atDepth 20) <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
