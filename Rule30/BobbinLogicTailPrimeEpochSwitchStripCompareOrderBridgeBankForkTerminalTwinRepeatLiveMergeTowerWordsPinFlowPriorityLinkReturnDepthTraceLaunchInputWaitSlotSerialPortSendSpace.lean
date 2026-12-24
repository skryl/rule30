import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendClock

/-! A blank eastern exterior fixes two following cells in
two ticks. Each subsequent factor of four in the transit
time permits at least three more arbitrary following bits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send

theorem two : Room 2 2 := by
  intro x h j l
  by_cases v : atDepth h-1-1<j
  · exact twice (clear x h) _ v
  have q : j+2=atDepth h := by unfold atDepth at *;omega
  have a : base x h (j+3)=false := if_neg (by omega)
  have b : Bridge.east (base x h) 1 (j+2)=base x h (j+2) :=
    clear x h _ (by omega)
  rw [Bridge.stepEast,b,Bridge.stepEast,Bridge.stepEast,Bridge.zero,
    show j+1+1=j+2 by omega,show j+1+2=j+3 by omega,a,localRule,localRule,localRule]
  exact (show ∀c u x : Bool,
    ((x ^^ (u || c)) ^^ ((u ^^ (c || false)) || c))=x by decide) _ _ _

theorem triple (k : Nat) : Room (4^k*2) (2+3*k) := by
  intro x h
  have g : Transit.Stride.Repeat (base x h) 2 (atDepth (h+2)) := by
    intro i l
    rw [frame]
    exact two x h _ (by omega)
  intro j u
  rw [← frame]
  exact g.stride (by decide) k _ (by unfold atDepth at *;omega)

theorem enlarge {p n m : Nat} (q : Room p n) (a : m≤n) (k : Nat) :
    Room (p*k) m :=
  fun x h _ l => scale (q x h) k _ (by unfold atDepth at *;omega)

theorem eight : Room 8 4 := enlarge (triple 1) (by decide) 1

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
