import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeRegister

/-! Each sweep is reversible on the whole infinite word.
Its inverse reads only two adjacent packets, with the inlet
in place of the previous packet at the first position. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe

def march (r : Packet) (p : Program) : Nat → Packet
  | 0 => r
  | n+1 => write (march r p n) (p n)

def sweep (r : Packet) (p : Program) : Program := fun i => march r p (i+1)

def undo (r : Packet) (p : Program) : Program
  | 0 => recover r (p 0)
  | i+1 => recover (p i) (p (i+1))

theorem backwards (r : Packet) (p : Program) : undo r (sweep r p)=p := by
  funext n
  cases n with
  | zero => exact invert r _
  | succ n => exact invert (march r p (n+1)) _

theorem forwards (r : Packet) (p : Program) : sweep r (undo r p)=p := by
  funext n
  induction n with
  | zero => exact onto r _
  | succ n ih =>
    change write (sweep r (undo r p) n) (recover (p n) (p (n+1)))=p (n+1)
    rw [ih,onto]

theorem passed (a : Row) (t r n : Nat) :
    live a t r n=march (state a t r) (word a t r) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [passage,ih,march]

theorem whole (a : Row) (t r : Nat) :
    word a (t+2) r=sweep (state a t r) (word a t r) := by
  funext n
  rw [retained,passed,sweep]

theorem restore (a : Row) (t r : Nat) : undo (state a t r) (word a (t+2) r)=word a t r := by
  rw [whole,backwards]

theorem firstSame {p q : Program} {k : Nat} (r : Packet) :
    (∀i : Nat,i<k → sweep r p i=sweep r q i) ↔ (∀i : Nat,i<k → p i=q i) := by
  constructor
  · intro h i l
    calc
      p i=undo r (sweep r p) i := by rw [backwards]
      _=undo r (sweep r q) i := by
        cases i with
        | zero => rw [undo,undo,h _ l]
        | succ i => rw [undo,undo,h _ (by omega),h _ l]
      _=q i := by rw [backwards]
  intro h i l
  induction i with
  | zero => rw [sweep,sweep,march,march,h _ l];rfl
  | succ i ih =>
    change write (sweep r p i) (p (i+1))=write (sweep r q i) (q (i+1))
    rw [ih (by omega),h _ l]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe
