import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweepTrigger

/-! Every chosen finite packet prefix returns on the same
row on a uniform schedule. Longer prefixes have correspondingly
larger bounds. No common period for the infinite word is used. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span.Sweep

def visits (m : Nat) := 2^(4*m+1)

theorem agree {x y z : Row} {j m : Nat}
    (g : Match x y (atDepth (22+depth z j+(4*m+1)))) :
    Same (view z x j) (view z y j) m := by
  refine ⟨g _ (by unfold atDepth;omega),?_⟩
  dsimp only [view,word,Port.Pipe.word]
  apply (Port.Pipe.length _).mp
  intro i l
  rw [Port.Pipe.tape,Port.Pipe.tape,Use.cell,Use.cell,Bridge.zero,Bridge.zero,position]
  exact g _ (by unfold atDepth;omega)

variable {z a : Row} {j : Nat} (h : Seed z)
include h

theorem repeats (f : In z j a) (m n k : Nat) :
    Same (view z (window a j (n+visits m*k)) j) (view z (window a j n) j) m := by
  have e : block j*(n+visits m*k)=block (j+(4*m+1))*k+block j*n := by
    rw [Nat.add_comm n,Nat.mul_add,←Nat.mul_assoc,visits,Span.size]
  apply agree
  rw [window,window,Depth.epoch,Depth.epoch,e,←Bridge.add]
  exact carried (scale (Span.fix h f _) k) _

theorem programmed (j m n : Nat) (s : Config) (k : Nat) :
    Same (view z (window (load z j (rewind z j s n) m) j (n+visits m*k)) j) s m := by
  have r := repeats h (valid z j (rewind z j s n) m) m n k
  have v := arbitrary h j m n s
  exact ⟨r.1.trans v.1,fun i l => (r.2 i l).trans (v.2 i l)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span.Sweep
