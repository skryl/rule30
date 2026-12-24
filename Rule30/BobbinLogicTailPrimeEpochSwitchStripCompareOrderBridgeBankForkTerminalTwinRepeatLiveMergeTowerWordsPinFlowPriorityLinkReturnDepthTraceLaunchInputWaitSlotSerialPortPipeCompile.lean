import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipePrefix

/-! A finite program occupies four adjacent cells per
instruction. The full correspondence also holds for infinite
tapes, without assuming that arbitrary tapes are periodic. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe

abbrev Program := Nat → Packet

def build (p : Program) (s n : Nat) : Stream :=
  match n with
  | 0 => fun _ => false
  | j+1 => prepend (p s) (build p (s+1) j)

def compile (p : Program) : Stream := fun i => build p 0 (i/4+1) i

def finite (p : Program) (n : Nat) : Stream := fun i =>
  if i<4*n then build p 0 n i else false

theorem reads (p : Program) (s n j : Nat) (l : j<n) :
    packet (build p s n) j=p (s+j) := by
  induction n generalizing s j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rw [build,packet,tail,first,Nat.add_zero]
    | succ j =>
      rw [build,encode,ih _ _ (by omega),show s+1+j=s+(j+1) by omega]

theorem coherent (p : Program) (n : Nat) :
    Same (compile p) (build p 0 n) (4*n) := by
  intro i l
  have g : Same (build p 0 (i/4+1)) (build p 0 n) (4*(i/4+1)) := by
    apply (length _).mpr
    intro j u
    rw [reads _ _ _ _ u,reads _ _ _ _ (by omega)]
  exact g i (by omega)

theorem compiled (p : Program) (j : Nat) : packet (compile p) j=p j := by
  have g := (length _).mp (coherent p (j+1)) j (by omega)
  exact g.trans ((reads _ _ _ _ (by omega)).trans (by rw [Nat.zero_add]))

theorem decode (v : Stream) : compile (packet v)=v :=
  ext (compiled _)

theorem suffix (p : Program) (n : Nat) :
    tail (compile p) n=compile (fun i => p (n+i)) := by
  apply ext
  intro i
  rw [shift,compiled,compiled]

theorem finiteCorrect (p : Program) (n j : Nat) (l : j<n) :
    packet (finite p n) j=p j := by
  have g : Same (finite p n) (build p 0 n) (4*n) := fun _ u => if_pos u
  rw [(length _).mp g _ l,reads _ _ _ _ l,Nat.zero_add]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe
