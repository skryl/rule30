import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweepPrefix

/-! One literal choice of the enable and four cells per
downstream packet. No choice of packet depends on the future
sequence of enables. The family covers every finite prefix
at every visit, with an explicit inverse on prefixes. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span.Sweep

def load (z : Row) (j : Nat) (s : Config) (m : Nat) :=
  Port.Pipe.mount (Use.Range.setBit z (atDepth (22+depth z j)) s.1)
    (22+depth z j) (Port.Pipe.finite s.2 m)

theorem across (z : Row) (j : Nat) (s : Config) (n : Nat) :
    history z j (rewind z j s n) n=s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [rewind,history,ih,redo]

theorem valid (z : Row) (j : Nat) (s : Config) (m : Nat) : In z j (load z j s m) := by
  intro i l
  rw [load,Port.Pipe.mount,if_neg (by omega),Use.Range.setBit,if_neg (by omega)]

theorem bounded (z : Row) (j : Nat) (s : Config) (m : Nat) :
    Port.Stops (load z j s m) (22+depth z j+4*m) := by
  intro i l
  rw [load,Port.Pipe.mount,if_pos (by unfold atDepth at *;omega),
    Port.Pipe.finite,if_neg (by unfold atDepth at *;omega)]

theorem loaded (z : Row) (j : Nat) (s : Config) (m : Nat) :
    Same (view z (load z j s m) j) s m := by
  refine ⟨?_,?_⟩
  · dsimp only [view,enable,bit,load,Port.Pipe.mount,Use.Range.setBit]
    rw [if_neg (by omega),if_pos rfl]
  intro i l
  dsimp only [view,word,load,Port.Pipe.word]
  rw [position,Port.Pipe.mounted,Port.Pipe.finiteCorrect _ _ _ l]

variable {z : Row} (h : Seed z)
include h

theorem run (j : Nat) (s : Config) (m n : Nat) :
    Same (view z (window (load z j s m) j n) j) (history z j s n) m := by
  rw [execute h (valid z j s m),all]
  exact loaded z j s m

theorem arbitrary (j m n : Nat) (s : Config) :
    Same (view z (window (load z j (rewind z j s n) m) j n) j) s m := by
  have g := run h j (rewind z j s n) m n
  rw [across] at g
  exact g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span.Sweep
