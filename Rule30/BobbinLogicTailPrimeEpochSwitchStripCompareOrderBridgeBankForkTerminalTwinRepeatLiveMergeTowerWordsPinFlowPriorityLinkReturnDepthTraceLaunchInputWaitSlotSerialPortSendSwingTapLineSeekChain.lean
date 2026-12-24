import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekLaunch

/-! Choose the equal-data case in each packet. The revised
carry XORs a new independent bit and reaches every destination.
A single change of the first operand changes all these writes. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek
open Use (cell)

def chain (a w : Nat → Bool) : Port.Pipe.Program := fun i => ⟨false,a i,a i,w i⟩

def fold (r : Bool) (w : Nat → Bool) : Nat → Bool
  | 0 => r
  | i+1 => w i ^^ fold r w i

theorem move (r : Bool) (a w : Nat → Bool) (i : Nat) :
    Port.Pipe.run r (chain a w) i=fold r w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Port.Pipe.run,ih,fold]
    simp [chain,Port.Pipe.apply,Use.Carry.gate]

theorem difference (r : Bool) (w : Nat → Bool) (i : Nat) :
    fold (!r) w i=(!fold r w i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [fold,fold,ih]
    cases w i <;> cases fold r w i <;> rfl

def board (d : Nat) (x y : Bool) (a w : Nat → Bool) (m : Nat) :=
  load Gap.source d x y (chain a w) m

theorem pinOnly (d : Nat) (x y : Bool) (a w : Nat → Bool) (m : Nat) (j : Int)
    (l : j≠atDepth (22+d+1)) :
    board d (!x) y a w m j=board d x y a w m j := by
  simp [board,load,Port.Pipe.mount,l]

def value (z : Row) (d m n i : Nat) :=
  cell (returns z (repeats d m) n) (delay d+2*i) (start d+4*i)

variable {d m i : Nat} (l : 8<d) (q : rate (4*m) ∣ delay d) (u : i≤m)
include l q u

theorem exactValue (x y : Bool) (a w : Nat → Bool) (n : Nat) :
    value (board d x y a w m) d m n i=fold (y ^^ x) w i := by
  have j := launch x y (chain a w) m l q n
  obtain ⟨_,_,_,_,_,_,_,_,f,g,_,t,_⟩ := j
  have r := (t i u).1
  rw [g,f,move] at r
  exact r

theorem propagation (x y : Bool) (a w : Nat → Bool) (n : Nat) :
    value (board d (!x) y a w m) d m n i=(!value (board d x y a w m) d m n i) := by
  rw [exactValue l q u,exactValue l q u,show (y ^^ (!x))=(!(y ^^ x)) by
    cases x <;> cases y <;> rfl,difference]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek
