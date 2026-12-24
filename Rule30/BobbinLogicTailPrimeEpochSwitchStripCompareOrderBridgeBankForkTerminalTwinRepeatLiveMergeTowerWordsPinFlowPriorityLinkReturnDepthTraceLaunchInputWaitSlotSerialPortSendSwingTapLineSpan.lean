import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGenerated

/-! Link any earlier level to any strictly higher one.
No assumption on the distances between markers is required.
The following terms name existing launches of one orbit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span

def stage (i k : Nat) := i+k+1

def In (z : Row) (j : Nat) (a : Row) :=
  Match a z (atDepth (22+depth z j))

def date (k n : Nat) := 2^k*(n+1)-1

def emit (a : Row) (i k n : Nat) := sample a i (date k n)

def receive (a : Row) (j n : Nat) := Depth.epoch a (block j) (n+1)

def bit (a : Row) (d : Nat) := a (atDepth (22+d))

def signal (z a : Row) (i k n : Nat) :=
  Use.cell (emit a i k n) (lag (depth z i)+1) (22+depth z (stage i k))

def polarity (z : Row) (i k : Nat) := !signal z z i k 0

theorem size (i k : Nat) : block (i+k)=block i*2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i+(k+1)=i+k+1 by omega,recurrence,ih,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem schedule (i k n : Nat) :
    block i*(2*date k n+1)+block i=block (stage i k)*(n+1) := by
  have p : 0<2^k*(n+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  rw [←Nat.mul_succ,show Nat.succ (2*date k n+1)=2*(2^k*(n+1)) by unfold date;omega,
    stage,recurrence,size,←Nat.mul_two]
  ac_rfl

theorem firstTime (i k n : Nat) :
    block i*(2*date k n+1)=block (stage i k)*n+block i*(2*date k 0+1) := by
  have f := schedule i k n
  have g := schedule i k 0
  rw [Nat.mul_succ (block (stage i k)) n] at f
  rw [Nat.mul_one] at g
  omega

theorem link (a : Row) (i k n : Nat) :
    advance (emit a i k n) i=receive a (stage i k) n := by
  rw [advance,emit,epochAt,Depth.epoch,Bridge.add,schedule];rfl

variable {z a : Row} {i k j : Nat} (h : Seed z)
include h

theorem farther (i k : Nat) : depth z i+k<depth z (stage i k) := by
  induction k with
  | zero => exact increase h.active h.blank i
  | succ k ih =>
    have q := increase h.active h.blank (stage i k)
    rw [show stage i (k+1)=stage i k+1 by unfold stage;omega]
    omega

theorem ready (f : In z (stage i k) a) (n : Nat) : Ready z i (emit a i k n) := by
  have q := farther h i k
  have b : Match a z (atDepth (22+depth z i+1)) :=
    fun u l => f u (by unfold atDepth at *;omega)
  intro j l
  exact (carried b (period*index i (date k n)) j l).trans (here h i (date k n) _ l)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span
