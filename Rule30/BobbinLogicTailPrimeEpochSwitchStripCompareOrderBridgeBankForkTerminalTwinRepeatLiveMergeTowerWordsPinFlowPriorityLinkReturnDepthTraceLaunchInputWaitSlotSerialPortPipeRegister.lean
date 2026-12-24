import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeMount

/-! Four adjacent incoming bits suffice for all four
writes. Their outputs are both the next control and the
packet read by the next sweep at this same position. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe
open Use (cell)

def op (a b c d e : Bool) := e ^^ Use.Carry.gate (b || a) c d

def write (r p : Packet) : Packet :=
  ⟨op r.u r.x r.y r.z p.u,
   op r.x r.y r.z p.u p.x,
   op r.y r.z p.u p.x p.y,
   op r.z p.u p.x p.y p.z⟩

def recover (r p : Packet) : Packet :=
  let u := op r.u r.x r.y r.z p.u
  let x := op r.x r.y r.z u p.x
  let y := op r.y r.z u x p.y
  ⟨u,x,y,op r.z u x y p.z⟩

theorem invert (r p : Packet) : recover r (write r p)=p := by
  simp [recover,write,op]

theorem onto (r p : Packet) : write r (recover r p)=p := by
  simp [recover,write,op]

theorem result (r p : Packet) : (write r p).z=apply r.z p := rfl

def state (a : Row) (t r : Nat) : Packet :=
  ⟨cell a t r,cell a t (r+1),cell a t (r+2),cell a t (r+3)⟩

def live (a : Row) (t r n : Nat) := state a (t+2*n) (r+4*n)

def word (a : Row) (t r : Nat) : Program := packet (tape a t (r+3))

theorem physical (a : Row) (t r : Nat) :
    state a (t+2) (r+4)=write (state a t r) (head (tape a t (r+3)) 0) := by
  rw [state]
  change (⟨cell a (t+2) (r+4),cell a (t+2) (r+1+4),
    cell a (t+2) (r+2+4),cell a (t+2) (r+3+4)⟩ : Packet)=_
  rw [gate,gate,gate,gate]
  rfl

theorem passage (a : Row) (t r n : Nat) :
    live a t r (n+1)=write (live a t r n) (word a t r n) := by
  rw [live,Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc,physical,word,packet,
    ←unread]
  rw [memory,show r+3+4*n=r+4*n+3 by omega]
  rfl

theorem retained (a : Row) (t r n : Nat) :
    word a (t+2) r n=live a t r (n+1) := by
  rw [word,packet,←unread,memory,live,Nat.mul_succ,Nat.mul_succ,
    show t+2+2*n=t+(2*n+2) by omega,show r+3+4*n=r+4*n+3 by omega,
    show r+(4*n+4)=r+4*n+4 by omega]
  rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe
