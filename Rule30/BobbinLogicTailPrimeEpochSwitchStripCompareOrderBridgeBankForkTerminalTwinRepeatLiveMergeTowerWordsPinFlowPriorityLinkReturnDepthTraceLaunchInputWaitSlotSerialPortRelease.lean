import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortMeet

/-! The controller forces the adjacent guard low in at
most two ticks from contact. No choice of the western
operand bits can affect this timing. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port
open Carrier (ray)

variable {x : Row} {d e t : Nat} (h : Controller x) (m : Mark x e)
    (l : 0<d) (a : d≤e)

include h m a

theorem value :
    Bridge.east x (lag d) (atDepth d)=decide (d<e) := by
  by_cases q : d<e
  · rw [decide_eq_true q,carried (prefixAt h m) _ _ (by unfold atDepth;omega),
      Bridge.east,Order.shift,Int.add_comm,aligned,seed]
    rcases near d with f|f
    · rw [f];exact (trace false false _).1
    rw [f];exact (trace false false _).2
  have g : d=e := by omega
  subst e
  rw [decide_eq_false q]
  exact (pulse h m).low

include l

theorem opens : Opens x (lag d) (atDepth d) := by
  have p := prefixAt h m
  have f := aligned d
  have q : 0<lag d := by unfold lag;omega
  by_cases g : sensor d= -25
  · refine Or.inl ?_
    rw [guard,carried p _ _ (by unfold atDepth;omega),Bridge.east,Order.shift,
      show 2*↑(lag d)+(atDepth d+1)= -24 by omega]
    exact Input.low _
  have u : sensor d= -26 := by rcases near d with v|v <;> omega
  have k : Bridge.east x (lag d+1) (atDepth d+1+1)=true := by
    rw [carried p _ _ (by unfold atDepth;omega),Bridge.east,Order.shift,
      show 2*↑(lag d+1:Nat)+(atDepth d+1+1)= -22 by omega,
      show lag d+1=lag d-1+2 by omega]
    exact permanent _
  refine Or.inr ?_
  unfold guard
  cases v : Bridge.east x (lag d+1) (atDepth d+1) with
  | false => exact Or.inl rfl
  | true =>
    refine Or.inr ?_
    rw [Bridge.stepEast,k,v]
    rfl

omit a in
theorem read (g : Meet x t (atDepth d)) :
    1≤ready x t (atDepth d) ∧ ready x t (atDepth d)≤3 ∧
    output x t (atDepth d)=(wire x t (atDepth d) ^^ decide (d<e)) := by
  obtain ⟨rfl,f⟩ := (eligible h m).mp g
  obtain ⟨q,v,b⟩ := clocked (opens h m l f)
  rw [pair,value h m f] at b
  exact ⟨q,v,b⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port
