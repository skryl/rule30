import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortTable

/-! The fastest westward path across an empty interval
implements a controlled toggle at the far end. No higher
bit can be affected by the control by the arrival tick. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
open Use (cell localStep)

def Agree (x y : Row) (m : Nat) := ∀i : Nat,m<i → x (atDepth i)=y (atDepth i)

def Empty (x : Row) (m h : Nat) := ∀i : Nat,m<i → i<h → x (atDepth i)=false

def base (x : Row) (h : Nat) : Row := fun j =>
  if j≤atDepth h then x j else false

variable {x y : Row} {m h k : Nat}

theorem behind (g : Agree x y m) (t i : Nat) (l : m+2*t<i) :
    cell x t i=cell y t i := by
  induction t generalizing i with
  | zero => simpa [cell,Bridge.zero] using g i (by omega)
  | succ t ih =>
    rw [show i=i-2+2 by omega,localStep,localStep,ih _ (by omega),
      ih (i-2+1) (by omega),ih (i-2) (by omega)]

theorem quiet (a : Empty x m h) (t i : Nat) (l : m+2*t<i) (u : i<h) :
    cell x t i=false := by
  induction t generalizing i with
  | zero => simpa [cell,Bridge.zero] using a i (by omega) u
  | succ t ih =>
    rw [show i=i-2+2 by omega,localStep,ih _ (by omega) (by omega),
      ih (i-2+1) (by omega) (by omega),ih (i-2) (by omega) (by omega)]
    rfl

theorem front (g : Agree x y m) (a : Empty x m h) (t : Nat) (l : m+2*t≤h) :
    cell x t (m+2*t)=(cell y t (m+2*t) ^^ (x (atDepth m) ^^ y (atDepth m))) := by
  induction t with
  | zero =>
    simp only [cell,Bridge.zero,Nat.mul_zero,Nat.add_zero]
    cases x (atDepth m) <;> cases y (atDepth m) <;> decide
  | succ t ih =>
    rw [show m+2*(t+1)=m+2*t+2 by omega,localStep,localStep,
      behind g t _ (by omega),← behind g t (m+2*t+1) (by omega),
      quiet a t _ (by omega) (by omega),ih (by omega)]
    simp only [Bool.false_or,Bool.xor_assoc]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
