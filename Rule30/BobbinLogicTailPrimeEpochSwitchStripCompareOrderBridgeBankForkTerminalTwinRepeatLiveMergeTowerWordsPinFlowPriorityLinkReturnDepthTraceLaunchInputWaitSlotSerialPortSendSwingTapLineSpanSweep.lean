import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanThird
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeBoard

/-! The entire downstream half-row participates in the
two-tick packet sweeps. The first three inlet bits are
fixed by the clock prefix. The fourth is the actual signal
XOR a time-dependent mask from that same prefix. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span.Sweep
open Port.Pipe (Packet)
abbrev Word := Port.Pipe.Program
open Use (cell)

def left (z : Row) (j : Nat) := 19+depth z j

def control (z : Row) (j : Nat) (e : Bool) (t : Nat) : Packet :=
  let p := Port.Pipe.state z (2*t) (left z j)
  ⟨p.u,p.x,p.y,p.z ^^ e⟩

def word (z a : Row) (j : Nat) := Port.Pipe.word a 0 (left z j)

def enable (z a : Row) (j : Nat) := bit a (depth z j)

def view (z a : Row) (j : Nat) := (enable z a j,word z a j)

def scan (z : Row) (j : Nat) (e : Bool) (p : Word) : Nat → Word
  | 0 => p
  | t+1 => Port.Pipe.sweep (control z j e t) (scan z j e p t)

def restore (z : Row) (j : Nat) (e : Bool) : Nat → Word → Word
  | 0,p => p
  | t+1,p => restore z j e t (Port.Pipe.undo (control z j e t) p)

theorem position (z : Row) (j : Nat) : left z j+3=22+depth z j := by unfold left;omega

theorem invert (z : Row) (j : Nat) (e : Bool) (t : Nat) (p : Word) :
    restore z j e t (scan z j e p t)=p := by
  induction t with
  | zero => rfl
  | succ t ih => rw [restore,scan,Port.Pipe.backwards,ih]

theorem onto (z : Row) (j : Nat) (e : Bool) (t : Nat) (p : Word) :
    scan z j e (restore z j e t p) t=p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => rw [restore,scan,ih,Port.Pipe.forwards]

variable {z a : Row} {j : Nat} (h : Seed z) (f : In z j a)
include h f

theorem inlet (t : Nat) :
    Port.Pipe.state a (2*t) (left z j)=control z j (enable z a j) t := by
  have q := (bound h.active h.blank j).2.pos
  dsimp only [control,Port.Pipe.state,cell]
  rw [carried f _ _ (by unfold atDepth left;omega),
    carried f _ (atDepth (left z j+1)) (by unfold atDepth left;omega),
    carried f _ (atDepth (left z j+2)) (by unfold atDepth left;omega),
    position,edge f,h.blank _ (by unfold atDepth;omega),Bool.xor_false]
  rfl

theorem steps (t : Nat) :
    Port.Pipe.word a (2*t) (left z j)=scan z j (enable z a j) (word z a j) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ,Port.Pipe.whole,inlet h f,ih,scan]

theorem recover (t : Nat) :
    restore z j (enable z a j) t (Port.Pipe.word a (2*t) (left z j))=word z a j := by
  rw [steps h f,invert]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span.Sweep
