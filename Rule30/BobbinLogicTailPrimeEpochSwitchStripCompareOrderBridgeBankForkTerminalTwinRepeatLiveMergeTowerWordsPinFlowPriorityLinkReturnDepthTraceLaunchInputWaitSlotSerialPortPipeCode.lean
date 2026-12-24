import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipe

/-! A packet and an arbitrary remaining half-row have a
unique joint encoding. The inverse has four bits of state
and never uses the incoming or outgoing carry. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe

def states (p : Packet) (r : Stream) : Nat → Packet
  | 0 => p
  | i+1 =>
    let w := states p r i
    ⟨w.x,w.y,w.z,r i ^^ mask w⟩

def prepend (p : Packet) (r : Stream) : Stream := fun i => (states p r i).u

theorem stateAt (p : Packet) (r : Stream) (i : Nat) :
    head (prepend p r) i=states p r i := by
  change (⟨(states p r i).u,(states p r i).x,(states p r i).y,(states p r i).z⟩ : Packet)=_
  rfl

theorem first (p : Packet) (r : Stream) : head (prepend p r) 0=p :=
  stateAt _ _ _

theorem rest (p : Packet) (r : Stream) : step (prepend p r)=r := by
  funext i
  rw [step,stateAt]
  change ((r i ^^ mask (states p r i)) ^^ mask (states p r i))=r i
  simp

theorem before (s : Stream) (i : Nat) :
    states (head s 0) (step s) i=head s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [states,ih]
    have q : (step s i ^^ mask (head s i))=s (i+4) := by rw [step];simp
    rw [q]
    rfl

theorem inverse (s : Stream) : prepend (head s 0) (step s)=s := by
  funext i
  exact congrArg Packet.u (before s i)

theorem unique {s w : Stream} (p : head s 0=head w 0) (r : step s=step w) : s=w := by
  calc
    s=prepend (head s 0) (step s) := (inverse s).symm
    _=prepend (head w 0) (step w) := by rw [p,r]
    _=w := inverse w

def tail (v : Stream) : Nat → Stream
  | 0 => v
  | n+1 => step (tail v n)

def packet (v : Stream) (n : Nat) := head (tail v n) 0

theorem tailAdd (v : Stream) (n j : Nat) : tail (tail v n) j=tail v (n+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [tail,ih,show n+(j+1)=n+j+1 by omega,tail]

theorem shift (v : Stream) (n j : Nat) : packet (tail v n) j=packet v (n+j) := by
  rw [packet,packet,tailAdd]

theorem encode (p : Packet) (r : Stream) (n : Nat) :
    packet (prepend p r) (n+1)=packet r n := by
  rw [Nat.add_comm,←shift,tail,tail,rest]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe
