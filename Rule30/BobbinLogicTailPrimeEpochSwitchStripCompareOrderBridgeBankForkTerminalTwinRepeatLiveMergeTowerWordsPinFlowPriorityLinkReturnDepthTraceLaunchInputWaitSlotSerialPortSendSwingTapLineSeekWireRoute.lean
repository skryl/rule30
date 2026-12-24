import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireBoard

/-! Both address branches transform the distant data. At each
synchronous return the choice is the earlier physical depth-six
XOR. Prefix agreement suffices for all of these operations. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire

def choice (k : Nat) (e : Bool) := if e then 8 else distance k

def Given (z : Row) (k : Nat) (e x y a b : Bool) :=
  let d := distance k
  Pair z k e ∧ payload z d=x ∧ target z d=y ∧ data z d 1=a ∧ data z d 2=b

variable {z r : Row} {k : Nat} {e x y a b : Bool}

theorem selects (g : Pair z k e) : Has z (choice k e) := by
  cases e with
  | false =>
    have h : low z=z := by
      funext i
      rw [low,Use.Range.setBit]
      split
      next l => rw [l,g.mode]
      rfl
    have p := g.far
    rw [h] at p
    exact p
  | true =>
    refine ⟨by change 0<(8:Nat);decide,g.mode,?_⟩
    intro i l u
    change i<8 at u
    exact zero g _ l (by unfold distance;omega) (by omega)

theorem pending (k : Nat) (e x y : Bool) (v : Port.Pipe.Stream) :
    Given (board k e x y v) k e x y (v 0) (v 1) :=
  ⟨placed k e x y v,(inputs k e x y v).1,(inputs k e x y v).2,
    dataBit k e x y v 0,dataBit k e x y v 1⟩

theorem keep (g : Given z k e x y a b)
    (f : Match r z (atDepth (23+(3+(distance k+4))))) :
    Given r k e x y a b := by
  obtain ⟨p,u,v,w,t⟩ := g
  have h : Match (low r) (low z) (atDepth (23+(3+(distance k+4)))) := by
    intro j l
    rw [low,low,Use.Range.setBit,Use.Range.setBit,f _ l]
  refine ⟨⟨(f _ (by unfold atDepth;omega)).trans p.base,
    (f _ (by unfold atDepth distance;omega)).trans p.mode,?_⟩,
    (f _ (by unfold atDepth;omega)).trans u,(f _ (by unfold atDepth;omega)).trans v,
    (f _ (by unfold atDepth start;omega)).trans w,(f _ (by unfold atDepth start;omega)).trans t⟩
  exact ⟨p.far.pos,(h _ (by unfold atDepth;omega)).trans p.far.one,
    fun i l a => (h _ (by unfold atDepth;omega)).trans (p.far.clear i l a)⟩

theorem act (g : Given z k e x y a b) : Act z k e x y a b := by
  obtain ⟨p,u,v,w,t⟩ := g
  have h := gate p
  dsimp only at h
  rw [u,v,w,t] at h
  exact h

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire
