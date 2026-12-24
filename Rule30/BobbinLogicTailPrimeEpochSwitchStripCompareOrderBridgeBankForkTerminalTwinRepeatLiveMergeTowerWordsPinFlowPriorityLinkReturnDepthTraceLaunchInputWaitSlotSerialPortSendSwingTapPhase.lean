import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTap

/-! The read-phase suffix admits an arbitrary independent
literal payload. Transfer the gate and stored-value statements
by exact agreement of the relevant rays. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
open Nor.Mux (Register)
open Use (cell)

theorem atRead {y : Row} (h : Loaded y false) (n : Nat) :
    regs (Bridge.east y (on n+4))=Nor.Mux.atHit y (on n) := by
  have r : cell y (on n+4) 16=false := firstResult h n
  simp only [Nor.Mux.atHit,Nor.initialState,Nor.sample,Nor.group,Nor.Mux.old,
    r,cell,regs,Nor.Mux.start] at *
  rw [r]

theorem setup (z : Row) : regs (armed z)=regs z := by
  rw [armed,show 366=on 0+4 by rfl,ctrl,atRead (Nor.Mux.prepare _ _ _ _),
    Nor.Mux.beginAt]
  rfl

theorem stepArmed (z : Row) :
    regs (Bridge.east (armed z) period)=Nor.Mux.execute (regs z) := by
  rw [armed,Bridge.add,show 366+period=on 1+4 by rfl,
    ctrl,atRead (Nor.Mux.prepare _ _ _ _),show 1=0+1 by rfl,
    Nor.Mux.program (Nor.Mux.prepare _ _ _ _),Nor.Mux.beginAt]
  rfl

theorem sendArmed (z : Row) : sent (armed z)=(Nor.Mux.execute (regs z)).c := by
  rw [sent,cell,armed,Bridge.add,show 366+24960=off 0+8580 by rfl]
  have e := (Nor.Mux.visible (z (atDepth 20)) (z (atDepth 21))
    (z (atDepth 22)) (z (atDepth 23))).1
  rw [Nor.Mux.written,cell] at e
  rw [ctrl,e]
  rfl

theorem four {z y : Row} (a : Match z y (atDepth 20)) (b : regs z=regs y) :
    Match z y (atDepth 24) := by
  intro i l
  by_cases q : atDepth 20<i
  · exact a i q
  have e : i=atDepth 20 ∨ i=atDepth 21 ∨ i=atDepth 22 ∨ i=atDepth 23 := by
    unfold atDepth at *;omega
  rcases e with rfl|rfl|rfl|rfl
  · exact congrArg (fun r : Register => r.a.w) b
  · exact congrArg (fun r : Register => r.a.k) b
  · exact congrArg (fun r : Register => r.a.b) b
  · exact congrArg Register.c b

theorem equal {z y : Row} (a : Match z y (atDepth 24)) : regs z=regs y := by
  rw [regs,regs,a _ (by unfold atDepth;omega),a _ (by unfold atDepth;omega),
    a _ (by unfold atDepth;omega),a _ (by unfold atDepth;omega)]

theorem transfer {z : Row} (h : Active z) :
    regs (Bridge.east z period)=Nor.Mux.execute (regs z) ∧
    sent z=(Nor.Mux.execute (regs z)).c := by
  have a := four (agree h (control z)) (setup z).symm
  refine ⟨(equal (carried a period)).trans (stepArmed z),?_⟩
  rw [←sendArmed z,sent,sent,cell,cell]
  exact carried a 24960 (atDepth 23) (by unfold atDepth;omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
