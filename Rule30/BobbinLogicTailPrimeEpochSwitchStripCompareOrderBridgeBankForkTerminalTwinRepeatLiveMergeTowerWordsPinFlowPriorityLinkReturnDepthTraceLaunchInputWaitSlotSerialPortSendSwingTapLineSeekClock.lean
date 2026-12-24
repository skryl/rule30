import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekLoad

/-! Uniform recurrence of any selected finite interval.
The distant data need no advance correction for the launch
time or for the XOR that will be produced there. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek

def count (r n : Nat) := 2^r*(n+1)-1

def returns (a : Row) (r n : Nat) := Span.receive a 3 (count r n)

theorem time (r n : Nat) : block 3*(count r n+1)=block (3+r)*(n+1) := by
  have b : 0<2^r*(n+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  rw [count,Nat.sub_add_cancel b,Span.size,Nat.mul_assoc]

theorem again {a : Row} (g : Active a) (r n : Nat) :
    Match (returns a r n) a (atDepth (23+(3+r))) := by
  rw [returns,Span.receive,Depth.epoch,time]
  exact scale (Tap.growth g (3+r)) (n+1)

def repeats (d m : Nat) := d+4*m

variable {z a : Row} {d m : Nat} {p : Port.Pipe.Program}

theorem marked (h : Has z d) (f : Match a z (atDepth (23+(3+repeats d m)))) :
    Has a d := by
  unfold repeats at f
  exact ⟨h.pos,(f _ (by unfold atDepth;omega)).trans h.one,
    fun i l u => (f _ (by unfold atDepth;omega)).trans (h.clear i l u)⟩

theorem relaunch (h : Armed z d p m) (f : Match a z (atDepth (23+(3+repeats d m)))) :
    Armed a d p m ∧ payload a d=payload z d ∧ target a d=target z d := by
  have q := marked h.1 f
  unfold repeats at f
  refine ⟨⟨q,(f _ (by unfold atDepth;omega)).trans h.2.1,h.2.2.1,?_⟩,
    f _ (by unfold atDepth;omega),f _ (by unfold atDepth;omega)⟩
  have v : Port.Pipe.Same (Port.Pipe.tape a 0 (start d)) (Port.Pipe.tape z 0 (start d))
      (4*m) := by
    intro i l
    rw [Port.Pipe.tape,Port.Pipe.tape,Use.cell,Use.cell,Bridge.zero,Bridge.zero]
    exact f _ (by unfold start atDepth;omega)
  exact fun i l => ((Port.Pipe.length m).mp v i l).trans (h.2.2.2 i l)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek
