import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapPhase

/-! The literal four-bit selector lives on every turn.
Its output at local tick 24,960 is the first bit of the
western strip on the next turn. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap

theorem atC (z : Row) : (regs z).c=z (atDepth 23) := rfl

variable {z : Row} (h : Active z)
include h

theorem valid (n : Nat) : Active (turn z n) := by
  induction n with
  | zero => rw [turn,Nat.mul_zero,Bridge.zero];exact h
  | succ n ih =>
    rw [turn,Nat.mul_succ,←Bridge.add]
    exact restored ih

theorem execute (n : Nat) :
    regs (turn z (n+1))=Nor.Mux.execute (regs (turn z n)) ∧
    sent (turn z n)=turn z (n+1) (atDepth 23) := by
  have g := transfer (valid h n)
  have q := g.2.trans (congrArg Nor.Mux.Register.c g.1).symm
  rw [atC] at q
  have a : turn z (n+1)=Bridge.east (turn z n) period := by
    rw [turn,Nat.mul_succ,←Bridge.add];rfl
  rw [a]
  exact ⟨g.1,q⟩

theorem run (n : Nat) : regs (turn z n)=Nor.Mux.iterate (regs z) n := by
  induction n with
  | zero => rw [turn,Nat.mul_zero,Bridge.zero,Nor.Mux.iterate]
  | succ n ih => rw [(execute h n).1,ih,Nor.Mux.iterate]

theorem wire (n : Nat) :
    let a := regs (turn z n)
    Use.cell z (period*n+24960) 23=(a.c ^^ !Nor.Mux.pick a.a) ∧
    Use.cell z (period*(n+1)) 23=Use.cell z (period*n+24960) 23 := by
  have g := (transfer (valid h n)).2
  have e := (execute h n).2.symm
  dsimp only
  have f : Use.cell z (period*n+24960) 23=sent (turn z n) := by
    rw [Use.cell,←Bridge.add];rfl
  rw [f]
  exact ⟨g,e⟩

theorem toggled : Bridge.east z period (atDepth 20)=(!z (atDepth 20)) := by
  have g := congrArg (fun r : Nor.Mux.Register => r.a.w) (transfer h).1
  simp only [regs,Nor.Mux.start,Nor.Mux.execute,Nor.twice] at g
  exact g

theorem firstFix : Fix z period (atDepth 20) := agree (restored h) h

theorem odd (n : Nat) :
    turn z (2*n+1) (atDepth 20)=(!z (atDepth 20)) := by
  have q := scale (Depth.twice (firstFix h)) n
  rw [turn,Nat.mul_succ,←Nat.mul_assoc,Nat.mul_two,←Bridge.add]
  exact (carried q period _ (by omega)).trans (toggled h)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
