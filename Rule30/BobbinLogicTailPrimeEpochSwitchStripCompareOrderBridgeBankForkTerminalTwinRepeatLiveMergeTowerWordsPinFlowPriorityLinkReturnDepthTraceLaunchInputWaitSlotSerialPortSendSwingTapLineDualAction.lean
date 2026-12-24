import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualBoard

/-! The XOR and its first independent operand supply the
next packet sweep simultaneously. Every two-tick output
packet is both a revised memory word and the next control. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual
open Use (cell)

def inlet (u e : Bool) : Port.Pipe.Packet := ⟨false,false,u,e⟩

def update (u e : Bool) (p : Port.Pipe.Packet) : Port.Pipe.Packet :=
  ⟨p.u,p.x ^^ Use.Carry.gate u e p.u,p.y ^^ Use.Carry.gate (e || u) p.u p.x,
    p.z ^^ Use.Carry.gate (p.u || e) p.x p.y⟩

def word (z : Row) := Port.Pipe.word z 0 27

theorem gate (u e : Bool) (p : Port.Pipe.Packet) :
    Port.Pipe.write (inlet u e) p=update u e p := by
  simp [inlet,Port.Pipe.write,Port.Pipe.op,update,Use.Carry.gate]

theorem controlsAt {a : Row} {u : Bool} (f : Gap.Mode a u) :
    Port.Pipe.state a 0 27=inlet u (a (-56)) := by
  have l : a (-53)=false := (f.1 _ (by decide)).trans (Gap.prepared.blank (-53) (by decide))
  have r : a (-54)=false := (f.1 _ (by decide)).trans (Gap.prepared.blank (-54) (by decide))
  simp only [Port.Pipe.state,cell,Bridge.zero]
  change Port.Pipe.Packet.mk (a (-53)) (a (-54)) (a (-55)) (a (-56))=_
  rw [l,r,f.2];rfl

variable {z : Row} {u v : Bool} (g : High z u v)
include g

theorem action :
    let b := advance z 2
    let e := written z 6
    e=(v ^^ u) ∧ Port.Pipe.state b 0 27=inlet u e ∧
      Port.Pipe.word b 2 27=Port.Pipe.sweep (inlet u e) (word b) ∧
      Port.Pipe.state b 2 31=update u e (word b 0) := by
  obtain ⟨f,w⟩ := enters g
  have h := controlsAt f
  rw [w] at h
  refine ⟨(launch g).2,h,?_,?_⟩
  · exact (Port.Pipe.whole (advance z 2) 0 27).trans (by rw [h];rfl)
  have q := Port.Pipe.physical (advance z 2) 0 27
  rw [h,gate] at q
  exact q

theorem every (n : Nat) :
    let d := Span.window z 3 n
    let b := sample z 2 n
    let e := written d 6
    Has d 6 ∧ e=(flip v n ^^ u) ∧ b (-56)=e ∧
      Port.Pipe.word b 2 27=Port.Pipe.sweep (inlet u e) (word b) ∧
      Port.Pipe.state b 2 31=update u e (word b 0) := by
  rw [beginAt]
  have h := forever g n
  exact ⟨(launch h).1,(action h).1,(enters h).2,(action h).2.2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual
