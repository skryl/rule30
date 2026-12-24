import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMuxSelect

/-! At the first read, all four operands are independent.
Programming C changes at most one initial cell. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux

def preset (w k b c : Bool) : Row := fun i =>
  if i=atDepth 23 then c ^^ b else Nor.preset w k b i

theorem only (w k b : Bool) (i : Int) (l : i≠atDepth 23) :
    preset w k b false i=preset w k b true i := by simp [preset,l]

theorem samePrefix (w k b c : Bool) :
    Match (preset w k b c) (Nor.preset w k b) (atDepth 23) :=
  fun _ l => if_neg (by omega)

theorem prepare (w k b c : Bool) : Loaded (preset w k b c) false := by
  intro i
  exact (samePrefix _ _ _ _ _ (by unfold atDepth;omega)).trans (Nor.prepare w k b i)

theorem finiteSeed (w k b c : Bool) : Ends (preset w k b c) := by
  apply Port.finite (clock (prepare w k b c)) (d:=23)
  intro i l
  rw [preset,if_neg (by omega),Nor.preset,if_neg (by unfold atDepth at *;omega),
    if_neg (by unfold atDepth at *;omega),if_neg (by unfold atDepth at *;omega),
    Swing.row,Return.install,if_neg (by unfold atDepth at l;omega)]

theorem pin (w k b c : Bool) :
    phase (preset w k b c)=phase (Nor.preset w k b) ∧
    change (preset w k b c)=change (Nor.preset w k b) := by
  have a := samePrefix w k b c
  have f : phase (preset w k b c)=phase (Nor.preset w k b) := by
    rw [phase,phase,a _ (by unfold atDepth;omega),a _ (by unfold atDepth;omega)]
  exact ⟨f,by rw [change,change,f,a _ (by unfold atDepth;omega)]⟩

theorem high (w k b c : Bool) : old (preset w k b c) 362=c := by
  have a := operand (prepare w k b c) 0
  obtain ⟨l,u⟩ := pin w k b c
  obtain ⟨p,q⟩ := encoding w k b
  have g : base (preset w k b c) 0=(c ^^ b) := by
    rw [base,entry,epoch,show 8192*(2*0)=0 by decide,Bridge.zero,preset,if_pos rfl]
  rw [l,u,p,q,g] at a
  refine a.trans ?_
  cases w <;> cases k <;> cases b <;> cases c <;> decide +kernel

theorem initial (w k b c : Bool) :
    initialState (preset w k b c) 362=⟨false,w,k,b⟩ := by
  have g := carried (samePrefix w k b c) (362+4)
  rw [← Nor.beginAt,initialState,initialState,sample,sample,group,group]
  simp only [Use.cell,g _ (by unfold atDepth;decide : atDepth 23<atDepth 16),
    g _ (by unfold atDepth;decide : atDepth 23<atDepth 20),
    g _ (by unfold atDepth;decide : atDepth 23<atDepth 21),
    g _ (by unfold atDepth;decide : atDepth 23<atDepth 22)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux
