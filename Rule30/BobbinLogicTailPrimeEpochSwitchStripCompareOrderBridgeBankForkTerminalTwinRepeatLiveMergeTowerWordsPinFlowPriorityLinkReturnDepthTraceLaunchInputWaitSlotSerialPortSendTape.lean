import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendWire
import Rule30.BobbinLogicTailPrimeEpochSwitchMarkerTape

/-! On the same physical row, the end of the eastward
comparison and its westbound return is the start of a
moving instruction stream. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
open Use (cell localStep)
open Marker (Op)

def scan (x : Row) (p h t : Nat) : Marker.Tape :=
  fun j => cell x (p+t) (h+2*t+j)

theorem advance (x : Row) (p h t : Nat) :
    scan x p h (t+1)=Marker.shift (scan x p h t) := by
  funext j
  unfold scan Marker.shift
  rw [← Nat.add_assoc p,show h+2*(t+1)+j=h+2*t+j+2 by omega,localStep]
  simp only [Nat.add_assoc]

theorem motion (x : Row) (p h t : Nat) :
    scan x p h t=Marker.evolve (scan x p h 0) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [advance,Marker.evolve,ih]

variable {x : Row} {p h : Nat} {v : Bool} {xs ys : List Op}

theorem split (a : Marker.Ready (scan x p h 0) v (xs++ys)) :
    let t := Marker.cost xs.length ys.length
    Marker.Ready (scan x p h t) (Marker.compute v xs) ys ∧
    Marker.Marked (scan x p h t) (Marker.compute v xs) ∧
    ∀j,4≤j → j<Marker.width ys.length →
      scan x p h t j=cell x p (h+(2*t+j)) := by
  dsimp only
  rw [motion]
  refine ⟨a.consume,a.consume.mark,?_⟩
  intro j lo hi
  simpa only [scan,Nat.mul_zero,Nat.add_zero] using a.unread j lo hi

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
