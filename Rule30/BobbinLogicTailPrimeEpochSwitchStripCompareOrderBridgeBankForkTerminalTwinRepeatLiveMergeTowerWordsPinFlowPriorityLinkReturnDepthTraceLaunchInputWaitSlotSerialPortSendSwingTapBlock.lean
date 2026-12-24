import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapChoose

/-! The four-turn output on C is the first new occupied
cell if it started low. Each doubling restores at least one
further cell while the selector continues running. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap

def stride (i : Nat) := 4*2^i

def block (i : Nat) := period*stride i

theorem recurrence (i : Nat) : block (i+1)=block i+block i := by
  rw [block,block,stride,stride,Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_two]
  simp only [Nat.mul_assoc]

theorem long (i : Nat) : 2≤block i := by
  have f : 0<2^i := Nat.pow_pos (by decide)
  unfold block stride period;omega

theorem fourSteps (w k b c : Bool) :
    Nor.Mux.iterate (Nor.Mux.start w k b c) 4=Nor.Mux.start w k b (!c) := by
  cases w <;> cases k <;> cases b <;> cases c <;> decide +kernel

variable {z : Row} (h : Active z)
include h

theorem whole :
    regs (turn z 4)=Nor.Mux.start (z (atDepth 20)) (z (atDepth 21))
      (z (atDepth 22)) (!z (atDepth 23)) := by
  rw [run h];exact fourSteps _ _ _ _

theorem first : turn z 4 (atDepth 23)=(!z (atDepth 23)) := by
  rw [←atC (turn z 4),whole h];rfl

theorem base : Fix z (block 0) (atDepth 23) := by
  intro i l
  by_cases u : atDepth 20<i
  · exact agree (valid h 4) h i u
  have e : i=atDepth 20 ∨ i=atDepth 21 ∨ i=atDepth 22 := by
    unfold atDepth at *;omega
  have g := whole h
  change turn z 4 i=z i
  rcases e with rfl|rfl|rfl
  · have a := congrArg (fun r : Nor.Mux.Register => r.a.w) g
    simpa only [regs,Nor.Mux.start] using a
  · have a := congrArg (fun r : Nor.Mux.Register => r.a.k) g
    simpa only [regs,Nor.Mux.start] using a
  have a := congrArg (fun r : Nor.Mux.Register => r.a.b) g
  simpa only [regs,Nor.Mux.start] using a

theorem growth (i : Nat) : Fix z (block i) (atDepth (23+i)) := by
  induction i with
  | zero => exact base h
  | succ i ih =>
    rw [recurrence,show atDepth (23+(i+1))=atDepth (23+i)-1 by unfold atDepth;omega]
    exact Depth.twice ih

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
