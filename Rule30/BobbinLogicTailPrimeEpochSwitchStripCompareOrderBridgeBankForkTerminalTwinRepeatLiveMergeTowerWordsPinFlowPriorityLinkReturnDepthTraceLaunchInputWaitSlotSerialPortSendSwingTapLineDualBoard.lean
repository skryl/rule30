import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualHigh
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeBoard

/-! A six-deep marker and two literal operand cells.
Every further physical site is an independent input.
The marker, operand and complemented target return forever. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual

def head (u v : Bool) :=
  Use.Range.setBit (Use.Range.setBit (Use.Range.setBit Gap.source (-54) true) (-55) u) (-56) v

def board (u v : Bool) (w : Port.Pipe.Stream) := Port.Pipe.mount (head u v) 30 w

theorem high (u v : Bool) (w : Port.Pipe.Stream) : High (board u v w) u v := by
  refine ⟨?_,?_,?_⟩
  · rw [Line.Ready,Gap.levelTwo]
    intro i l
    by_cases q : i= -54
    · have g := atLevel Gap.prepared (here Gap.prepared 2 0)
      rw [level,Gap.levelTwo] at g
      rw [q]
      exact (show board u v w (-54)=true by simp [board,Port.Pipe.mount,head,
        Use.Range.setBit,atDepth]).trans g.one.symm
    have h := (record Gap.prepared.active Gap.prepared.blank 2).still
    rw [Gap.levelTwo] at h
    unfold atDepth at l
    rw [board,Port.Pipe.mount,if_neg (by unfold atDepth;omega),head,
      Use.Range.setBit,if_neg (by omega),Use.Range.setBit,if_neg (by omega),
      Use.Range.setBit,if_neg q]
    exact (h _ (by unfold atDepth;omega)).symm
  · simp [board,Port.Pipe.mount,head,Use.Range.setBit,atDepth]
  simp [board,Port.Pipe.mount,head,Use.Range.setBit,atDepth]

theorem data (u v : Bool) (w : Port.Pipe.Stream) : Port.Pipe.tape (board u v w) 0 30=w :=
  Port.Pipe.mounted _ _ _

theorem independent (u v u' v' : Bool) (w : Port.Pipe.Stream) (j : Int)
    (l : j≠ -55) (s : j≠ -56) : board u v w j=board u' v' w j := by
  simp [board,Port.Pipe.mount,head,Use.Range.setBit,l,s]

theorem finite {w : Port.Pipe.Stream} {m : Nat} (h : ∀i : Nat,m≤i → w i=false)
    (u v : Bool) : Port.Stops (board u v w) (30+m) := by
  intro j l
  rw [board,Port.Pipe.mount,if_pos (by unfold atDepth at *;omega)]
  exact h _ (by unfold atDepth at *;omega)

variable {z : Row} {u v : Bool} (g : High z u v)
include g

theorem active : Active z :=
  fun i => (back Gap.prepared g.ready _ (by unfold atDepth;omega)).trans (Gap.prepared.active i)

theorem forever (n : Nat) : High (Span.window z 3 n) u (flip v n) := by
  induction n with
  | zero => rw [Span.window,Depth.epoch,Nat.mul_zero,Bridge.zero];simp [flip,g]
  | succ n ih =>
    change High (Span.receive z 3 n) u _
    rw [arrive,advanceFlip]
    exact cycle ih

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual
