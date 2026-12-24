import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorRun

/-! W, K and B are freely chosen. A triangular encoding
of the last three initial bits compensates for the short
evolution before the first hit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor

def correction (w k : Bool) := k ^^ (!w)

def preset (w k b : Bool) : Row := fun i =>
  if i=atDepth 20 then w else
  if i=atDepth 21 then correction w k else
  if i=atDepth 22 then b ^^ correction w k else Swing.row false i

theorem prepare (w k b : Bool) : Loaded (preset w k b) false := by
  intro i
  rw [preset,if_neg (by unfold atDepth;omega),if_neg (by unfold atDepth;omega),
    if_neg (by unfold atDepth;omega)]
  exact Swing.loaded false i

theorem finiteSeed (w k b : Bool) : Ends (preset w k b) := by
  apply Port.finite (clock (prepare w k b)) (d:=22)
  intro i l
  rw [preset,if_neg (by unfold atDepth at *;omega),if_neg (by unfold atDepth at *;omega),
    if_neg (by omega),Swing.row,Return.install,if_neg (by unfold atDepth at l;omega)]

theorem encoding (w k b : Bool) :
    phase (preset w k b)=index w (correction w k) ∧
    change (preset w k b)=((b ^^ correction w k) ^^ (w || correction w k)) := by
  have g : phase (preset w k b)=index w (correction w k) := by
    simp [phase,preset,atDepth]
  refine ⟨g,?_⟩
  rw [change,g,(values w (correction w k)).2.2]
  simp [preset,atDepth]

theorem beginAt (w k b : Bool) :
    initialState (preset w k b) 362=⟨false,w,k,b⟩ := by
  have a := begins (prepare w k b) 0
  obtain ⟨p,q⟩ := encoding w k b
  rw [p,q] at a
  refine a.trans ?_
  cases w <;> cases k <;> cases b <;> decide +kernel

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor
