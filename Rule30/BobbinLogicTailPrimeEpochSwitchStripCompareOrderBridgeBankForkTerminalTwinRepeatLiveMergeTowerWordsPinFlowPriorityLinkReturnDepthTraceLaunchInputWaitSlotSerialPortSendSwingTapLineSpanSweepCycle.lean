import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweep

/-! A level visit alternates the enable and applies a
reversible map to an entire infinite word. This accounts
for every intervening tick, including other launches. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span.Sweep

abbrev Config := Bool × Word

def ticks (j : Nat) := 262144*stride j

def next (z : Row) (j : Nat) (s : Config) : Config :=
  (!s.1,scan z j s.1 s.2 (ticks j))

def back (z : Row) (j : Nat) (s : Config) : Config :=
  (!s.1,restore z j (!s.1) (ticks j) s.2)

def history (z : Row) (j : Nat) (s : Config) : Nat → Config
  | 0 => s
  | n+1 => next z j (history z j s n)

theorem span (j : Nat) : 2*ticks j=block j := by unfold ticks block period;omega

theorem undo (z : Row) (j : Nat) (s : Config) : back z j (next z j s)=s := by
  simp [back,next,invert]

theorem redo (z : Row) (j : Nat) (s : Config) : next z j (back z j s)=s := by
  simp [back,next,onto]

theorem move (a : Row) (t r : Nat) :
    Port.Pipe.word (Bridge.east a t) 0 r=Port.Pipe.word a t r := by
  rw [Port.Pipe.word,Port.Pipe.word]
  congr 1

variable {z a : Row} {j : Nat} (h : Seed z) (f : In z j a)
include h f

theorem visit (n : Nat) : In z j (window a j n) := repeated h f n

theorem cycle :
    view z (advance a j) j=next z j (view z a j) := by
  have g := actual h f 0
  rw [receive,Depth.epoch,Nat.mul_one,show decide (0%2=0)=true by decide,
    Bool.xor_true] at g
  have b : word z (advance a j) j=scan z j (enable z a j) (word z a j) (ticks j) := by
    rw [word,advance,move,←span,steps h f]
  exact Prod.ext g b

theorem execute (n : Nat) :
    view z (window a j n) j=history z j (view z a j) n := by
  induction n with
  | zero => rw [window,Depth.epoch,Nat.mul_zero,Bridge.zero,history]
  | succ n ih =>
    have q : window a j (n+1)=advance (window a j n) j := by
      rw [window,Depth.epoch,Nat.mul_succ,←Bridge.add];rfl
    rw [q,cycle h (visit h f n),ih,history]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span.Sweep
